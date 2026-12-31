// Natural numbers of any size, for bigint.cc: rows of 64-bit digits ("limbs"), outside the heap.
// Nothing here knows of terms, so that it can be tested alone (tests/mag_test.cc).
#pragma once
#include "transform.h"
#include "transform_fp.h"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <initializer_list>
#include <utility>
#include <vector>

namespace mag {

using Limb = uint64_t;
using Wide = unsigned __int128;

// The limbs of a number, the lowest first, no zero at the end. Used like a std::vector, but up to Own limbs need no
// malloc, which would take longer than the arithmetic on them
class Mag {
  static constexpr size_t Own = 10;
  Limb *p = own;
  size_t n = 0, room = Own;
  Limb own[Own];

  void grow(size_t to) {
    if (to > room) {
      size_t more = std::max(to, 2 * room);
      Limb *q = new Limb[more];
      std::copy(p, p + n, q);
      drop();
      p = q;
      room = more;
    }
  }
  void copy(const Mag &b) {
    if (b.p == b.own && p == own) {
      copyOwn(b);
      n = b.n;
    } else {
      n = 0;
      append(b.begin(), b.end());
    }
  }
  void drop() {
    if (p != own) {
      delete[] p;
    }
  }
  // All of it, whatever n is: a few instructions, where a copy of n limbs is a call
  void copyOwn(const Mag &b) { std::memcpy(own, b.own, sizeof own); }
  void take(Mag &b) { // this has nothing
    if (b.p == b.own) {
      copyOwn(b);
    } else {
      p = std::exchange(b.p, b.own);
      room = std::exchange(b.room, Own);
    }
    n = std::exchange(b.n, 0);
  }

public:
  Mag() {}
  explicit Mag(size_t size) { resize(size); }
  Mag(const Limb *from, const Limb *to) { append(from, to); }
  Mag(std::initializer_list<Limb> l) { append(l.begin(), l.end()); }
  Mag(const Mag &b) { copy(b); }
  Mag(Mag &&b) noexcept { take(b); }
  ~Mag() { drop(); }
  Mag &operator=(const Mag &b) {
    if (this != &b) {
      copy(b);
    }
    return *this;
  }
  Mag &operator=(Mag &&b) noexcept {
    if (this != &b) {
      drop();
      p = own;
      room = Own;
      take(b);
    }
    return *this;
  }
  void swap(Mag &b) { std::swap(*this, b); }

  size_t size() const { return n; }
  bool empty() const { return !n; }
  Limb *data() { return p; }
  const Limb *data() const { return p; }
  Limb *begin() { return p; }
  Limb *end() { return p + n; }
  const Limb *begin() const { return p; }
  const Limb *end() const { return p + n; }
  Limb &operator[](size_t i) { return p[i]; }
  Limb operator[](size_t i) const { return p[i]; }
  Limb &back() { return p[n - 1]; }
  Limb back() const { return p[n - 1]; }
  bool operator==(const Mag &b) const { return n == b.n && std::equal(p, p + n, b.p); }

  void clear() { n = 0; }
  void resize(size_t size) { // new limbs are 0
    if (size > n) {
      grow(size);
      if (!n && p == own) {
        std::memset(own, 0, sizeof own);
      } else {
        std::fill(p + n, p + size, 0);
      }
    }
    n = size;
  }
  void append(const Limb *from, const Limb *to) { // not of this
    grow(n + (size_t)(to - from));
    std::copy(from, to, p + n);
    n += (size_t)(to - from);
  }
  void push_back(Limb x) {
    grow(n + 1);
    p[n++] = x;
  }
  void pop_back() { --n; }
};

// For processors with fast loops below. EDOXA_PLAIN_LIMBS leaves them out, for a test of the others
#if (defined(__aarch64__) || defined(__x86_64__)) && !defined(EDOXA_PLAIN_LIMBS)
#define EDOXA_FAST_LIMBS
#endif
// From so many limbs on the methods for long numbers are faster: measured on an Apple M3, with the fast loops and without.
// Not measured on a processor of the x86-64 family
#ifdef EDOXA_FAST_LIMBS
const size_t KaratsubaFrom = 28, SquareFrom = 56, ToomFrom = 90, DivideFrom = 48;
#else
const size_t KaratsubaFrom = 28, SquareFrom = 28, ToomFrom = 80, DivideFrom = 48;
#endif
// Those for the transform, and a factor for that of transform.h, see `transformed`
#if defined(EDOXA_FP_TRANSFORM)
const size_t TransformFrom = 300;
const double OldTransform = 0.69;
#elif defined(EDOXA_FAST_LIMBS)
const size_t TransformFrom = 1500;
const double OldTransform = 0.69;
#else
const size_t TransformFrom = 400;
const double OldTransform = 0.33;
#endif

// Division by Newton's method, and the inverse for it from this length on. The first must be larger by more than 1
const size_t NewtonFrom = 800, InverseFrom = 400;

inline void trim(Mag &a) {
  while (!a.empty() && !a.back()) {
    a.pop_back();
  }
}
inline size_t bitsOf(const Mag &a) { return a.empty() ? 0 : a.size() * 64 - (size_t)__builtin_clzll(a.back()); }
inline Mag ofLimb(Limb x) { return x ? Mag{x} : Mag{}; }

// --- On n limbs in a row. r may be a or b where nothing else is said ---

inline int cmpN(const Limb *a, const Limb *b, size_t n) {
  while (n--) {
    if (a[n] != b[n]) {
      return a[n] < b[n] ? -1 : 1;
    }
  }
  return 0;
}
#ifdef EDOXA_FAST_LIMBS
// Four limbs at a time, for n > 0, a multiple of 4, with the carry of the processor, which C++ cannot name: about 0.8 cycles
// for a limb of a sum and 1.2 for one of a product (Apple M3), a third of what the loops in C++ take.
// `volatile`: GCC leaves out an __asm__ whose results are not used, even if it writes to memory.
// Addition and its twin subtraction are the same but for the instructions that add or subtract: a change of one belongs into
// the other as well
#ifdef __aarch64__

// r = a + b + c; the carry in c
inline Limb addFours(Limb *r, const Limb *a, const Limb *b, size_t n, Limb c) {
  Limb a0, a1, a2, a3, b0, b1, b2, b3;
  __asm__ volatile(R"(
    // the carry from c into the flags
    cmp   %[c], #1
  1:
    // four limbs of a and four of b
    ldp   %[a0], %[a1], [%[a]], #32
    ldp   %[a2], %[a3], [%[a], #-16]
    ldp   %[b0], %[b1], [%[b]], #32
    ldp   %[b2], %[b3], [%[b], #-16]
    sub   %[n], %[n], #4

    adcs  %[a0], %[a0], %[b0]
    adcs  %[a1], %[a1], %[b1]
    adcs  %[a2], %[a2], %[b2]
    adcs  %[a3], %[a3], %[b3]

    stp   %[a0], %[a1], [%[r]], #32
    stp   %[a2], %[a3], [%[r], #-16]
    cbnz  %[n], 1b
    // the carry from the flags into c
    cset  %[c], cs
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [b] "+&r"(b), [n] "+&r"(n), [c] "+&r"(c),
      [a0] "=&r"(a0), [a1] "=&r"(a1), [a2] "=&r"(a2), [a3] "=&r"(a3),
      [b0] "=&r"(b0), [b1] "=&r"(b1), [b2] "=&r"(b2), [b3] "=&r"(b3)
    :
    : "cc", "memory");
  return c;
}
// r = a - b - c; the borrow in c. Here the processor's carry says that there is none
inline Limb subFours(Limb *r, const Limb *a, const Limb *b, size_t n, Limb c) {
  Limb a0, a1, a2, a3, b0, b1, b2, b3;
  __asm__ volatile(R"(
    // the borrow from c into the flags
    cmp   xzr, %[c]
  1:
    // four limbs of a and four of b
    ldp   %[a0], %[a1], [%[a]], #32
    ldp   %[a2], %[a3], [%[a], #-16]
    ldp   %[b0], %[b1], [%[b]], #32
    ldp   %[b2], %[b3], [%[b], #-16]
    sub   %[n], %[n], #4

    sbcs  %[a0], %[a0], %[b0]
    sbcs  %[a1], %[a1], %[b1]
    sbcs  %[a2], %[a2], %[b2]
    sbcs  %[a3], %[a3], %[b3]

    stp   %[a0], %[a1], [%[r]], #32
    stp   %[a2], %[a3], [%[r], #-16]
    cbnz  %[n], 1b
    // the borrow from the flags into c
    cset  %[c], cc
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [b] "+&r"(b), [n] "+&r"(n), [c] "+&r"(c),
      [a0] "=&r"(a0), [a1] "=&r"(a1), [a2] "=&r"(a2), [a3] "=&r"(a3),
      [b0] "=&r"(b0), [b1] "=&r"(b1), [b2] "=&r"(b2), [b3] "=&r"(b3)
    :
    : "cc", "memory");
  return c;
}

// r += a * x + c; the limb above in c. First the lower halves of the products, then the upper ones and c: so only the second
// row of additions has to wait for the four limbs before
inline Limb addMulFours(Limb *r, const Limb *a, size_t n, Limb x, Limb c) {
  Limb a0, a1, a2, a3, l0, l1, l2, l3, r0, r1, r2, r3;
  __asm__ volatile(R"(
  1:
    // four limbs of a and four of r
    ldp   %[a0], %[a1], [%[a]], #32
    ldp   %[a2], %[a3], [%[a], #-16]
    ldp   %[r0], %[r1], [%[r]]
    ldp   %[r2], %[r3], [%[r], #16]

    // the lower halves of the products in l0 to l3
    mul   %[l0], %[a0], %[x]
    mul   %[l1], %[a1], %[x]
    mul   %[l2], %[a2], %[x]
    mul   %[l3], %[a3], %[x]
    // the upper halves in a0 to a3
    umulh %[a0], %[a0], %[x]
    umulh %[a1], %[a1], %[x]
    umulh %[a2], %[a2], %[x]
    umulh %[a3], %[a3], %[x]
    sub   %[n], %[n], #4

    // the lower halves into r; the carry into the last upper half
    adds  %[r0], %[r0], %[l0]
    adcs  %[r1], %[r1], %[l1]
    adcs  %[r2], %[r2], %[l2]
    adcs  %[r3], %[r3], %[l3]
    cinc  %[a3], %[a3], cs
    // c and the upper halves into r, one limb higher; the last one is the new c
    adds  %[r0], %[r0], %[c]
    adcs  %[r1], %[r1], %[a0]
    adcs  %[r2], %[r2], %[a1]
    adcs  %[r3], %[r3], %[a2]
    cinc  %[c], %[a3], cs

    stp   %[r0], %[r1], [%[r]], #32
    stp   %[r2], %[r3], [%[r], #-16]
    cbnz  %[n], 1b
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [n] "+&r"(n), [c] "+&r"(c),
      [a0] "=&r"(a0), [a1] "=&r"(a1), [a2] "=&r"(a2), [a3] "=&r"(a3),
      [l0] "=&r"(l0), [l1] "=&r"(l1), [l2] "=&r"(l2), [l3] "=&r"(l3),
      [r0] "=&r"(r0), [r1] "=&r"(r1), [r2] "=&r"(r2), [r3] "=&r"(r3)
    : [x] "r"(x)
    : "cc", "memory");
  return c;
}
// r = a * x + c, in the same way but for r
inline Limb mulFours(Limb *r, const Limb *a, size_t n, Limb x, Limb c) {
  Limb a0, a1, a2, a3, l0, l1, l2, l3;
  __asm__ volatile(R"(
  1:
    // four limbs of a
    ldp   %[a0], %[a1], [%[a]], #32
    ldp   %[a2], %[a3], [%[a], #-16]

    // the lower halves of the products in l0 to l3
    mul   %[l0], %[a0], %[x]
    mul   %[l1], %[a1], %[x]
    mul   %[l2], %[a2], %[x]
    mul   %[l3], %[a3], %[x]
    // the upper halves in a0 to a3
    umulh %[a0], %[a0], %[x]
    umulh %[a1], %[a1], %[x]
    umulh %[a2], %[a2], %[x]
    umulh %[a3], %[a3], %[x]
    sub   %[n], %[n], #4

    // c and the upper halves to the lower ones, one limb higher; the last one is the new c
    adds  %[l0], %[l0], %[c]
    adcs  %[l1], %[l1], %[a0]
    adcs  %[l2], %[l2], %[a1]
    adcs  %[l3], %[l3], %[a2]
    cinc  %[c], %[a3], cs

    stp   %[l0], %[l1], [%[r]], #32
    stp   %[l2], %[l3], [%[r], #-16]
    cbnz  %[n], 1b
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [n] "+&r"(n), [c] "+&r"(c),
      [a0] "=&r"(a0), [a1] "=&r"(a1), [a2] "=&r"(a2), [a3] "=&r"(a3),
      [l0] "=&r"(l0), [l1] "=&r"(l1), [l2] "=&r"(l2), [l3] "=&r"(l3)
    : [x] "r"(x)
    : "cc", "memory");
  return c;
}
// r -= a * x + c, in the same way
inline Limb subMulFours(Limb *r, const Limb *a, size_t n, Limb x, Limb c) {
  Limb a0, a1, a2, a3, l0, l1, l2, l3, r0, r1, r2, r3;
  __asm__ volatile(R"(
  1:
    // four limbs of a and four of r
    ldp   %[a0], %[a1], [%[a]], #32
    ldp   %[a2], %[a3], [%[a], #-16]
    ldp   %[r0], %[r1], [%[r]]
    ldp   %[r2], %[r3], [%[r], #16]

    // the lower halves of the products in l0 to l3
    mul   %[l0], %[a0], %[x]
    mul   %[l1], %[a1], %[x]
    mul   %[l2], %[a2], %[x]
    mul   %[l3], %[a3], %[x]
    // the upper halves in a0 to a3
    umulh %[a0], %[a0], %[x]
    umulh %[a1], %[a1], %[x]
    umulh %[a2], %[a2], %[x]
    umulh %[a3], %[a3], %[x]
    sub   %[n], %[n], #4

    // the lower halves from r; the borrow into the last upper half
    subs  %[r0], %[r0], %[l0]
    sbcs  %[r1], %[r1], %[l1]
    sbcs  %[r2], %[r2], %[l2]
    sbcs  %[r3], %[r3], %[l3]
    cinc  %[a3], %[a3], cc
    // c and the upper halves from r, one limb higher; the last one is the new c
    subs  %[r0], %[r0], %[c]
    sbcs  %[r1], %[r1], %[a0]
    sbcs  %[r2], %[r2], %[a1]
    sbcs  %[r3], %[r3], %[a2]
    cinc  %[c], %[a3], cc

    stp   %[r0], %[r1], [%[r]], #32
    stp   %[r2], %[r3], [%[r], #-16]
    cbnz  %[n], 1b
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [n] "+&r"(n), [c] "+&r"(c),
      [a0] "=&r"(a0), [a1] "=&r"(a1), [a2] "=&r"(a2), [a3] "=&r"(a3),
      [l0] "=&r"(l0), [l1] "=&r"(l1), [l2] "=&r"(l2), [l3] "=&r"(l3),
      [r0] "=&r"(r0), [r1] "=&r"(r1), [r2] "=&r"(r2), [r3] "=&r"(r3)
    : [x] "r"(x)
    : "cc", "memory");
  return c;
}

#else // x86-64: `dec` and `lea` leave the carry alone, `mul` does not

// r = a + b + c; the carry in c
inline Limb addFours(Limb *r, const Limb *a, const Limb *b, size_t n, Limb c) {
  Limb a0, a1, a2, a3;
  __asm__ volatile(R"(
    shrq  $2, %[n]
    # the carry from c into the flags
    negq  %[c]
  1:
    # four limbs of a
    movq  (%[a]), %[a0]
    movq  8(%[a]), %[a1]
    movq  16(%[a]), %[a2]
    movq  24(%[a]), %[a3]
    # and four of b
    adcq  (%[b]), %[a0]
    adcq  8(%[b]), %[a1]
    adcq  16(%[b]), %[a2]
    adcq  24(%[b]), %[a3]

    movq  %[a0], (%[r])
    movq  %[a1], 8(%[r])
    movq  %[a2], 16(%[r])
    movq  %[a3], 24(%[r])

    leaq  32(%[a]), %[a]
    leaq  32(%[b]), %[b]
    leaq  32(%[r]), %[r]
    decq  %[n]
    jnz   1b
    # the carry from the flags into c: `movl` leaves them alone, `xorl` would not
    movl  $0, %k[c]
    adcq  $0, %[c]
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [b] "+&r"(b), [n] "+&r"(n), [c] "+&r"(c),
      [a0] "=&r"(a0), [a1] "=&r"(a1), [a2] "=&r"(a2), [a3] "=&r"(a3)
    :
    : "cc", "memory");
  return c;
}
// r = a - b - c; the borrow in c
inline Limb subFours(Limb *r, const Limb *a, const Limb *b, size_t n, Limb c) {
  Limb a0, a1, a2, a3;
  __asm__ volatile(R"(
    shrq  $2, %[n]
    # the borrow from c into the flags
    negq  %[c]
  1:
    # four limbs of a
    movq  (%[a]), %[a0]
    movq  8(%[a]), %[a1]
    movq  16(%[a]), %[a2]
    movq  24(%[a]), %[a3]
    # and four of b
    sbbq  (%[b]), %[a0]
    sbbq  8(%[b]), %[a1]
    sbbq  16(%[b]), %[a2]
    sbbq  24(%[b]), %[a3]

    movq  %[a0], (%[r])
    movq  %[a1], 8(%[r])
    movq  %[a2], 16(%[r])
    movq  %[a3], 24(%[r])

    leaq  32(%[a]), %[a]
    leaq  32(%[b]), %[b]
    leaq  32(%[r]), %[r]
    decq  %[n]
    jnz   1b
    # the borrow from the flags into c: `movl` leaves them alone, `xorl` would not
    movl  $0, %k[c]
    adcq  $0, %[c]
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [b] "+&r"(b), [n] "+&r"(n), [c] "+&r"(c),
      [a0] "=&r"(a0), [a1] "=&r"(a1), [a2] "=&r"(a2), [a3] "=&r"(a3)
    :
    : "cc", "memory");
  return c;
}

// r += a * x + c; the limb above in c. First the four products, the last one in rdx and rax; then c and their upper halves
// are added to the lower ones, and that sum to r
inline Limb addMulFours(Limb *r, const Limb *a, size_t n, Limb x, Limb c) {
  Limb l0, l1, l2, h0, h1, h2;
  __asm__ volatile(R"(
    shrq  $2, %[n]
  1:
    # the products of four limbs of a: h0:l0, h1:l1, h2:l2 and rdx:rax
    movq  (%[a]), %%rax
    mulq  %[x]
    movq  %%rax, %[l0]
    movq  %%rdx, %[h0]

    movq  8(%[a]), %%rax
    mulq  %[x]
    movq  %%rax, %[l1]
    movq  %%rdx, %[h1]

    movq  16(%[a]), %%rax
    mulq  %[x]
    movq  %%rax, %[l2]
    movq  %%rdx, %[h2]

    movq  24(%[a]), %%rax
    mulq  %[x]

    # c and the upper halves to the lower ones: rdx:rax:l2:l1:l0 = a * x + c
    addq  %[c], %[l0]
    adcq  %[h0], %[l1]
    adcq  %[h1], %[l2]
    adcq  %[h2], %%rax
    adcq  $0, %%rdx

    # four limbs of r, in h0, h1, h2 and c
    movq  (%[r]), %[h0]
    movq  8(%[r]), %[h1]
    movq  16(%[r]), %[h2]
    movq  24(%[r]), %[c]
    # that sum into them; the carry into rdx
    addq  %[l0], %[h0]
    adcq  %[l1], %[h1]
    adcq  %[l2], %[h2]
    adcq  %%rax, %[c]
    adcq  $0, %%rdx

    movq  %[h0], (%[r])
    movq  %[h1], 8(%[r])
    movq  %[h2], 16(%[r])
    movq  %[c], 24(%[r])
    movq  %%rdx, %[c]

    leaq  32(%[a]), %[a]
    leaq  32(%[r]), %[r]
    decq  %[n]
    jnz   1b
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [n] "+&r"(n), [c] "+&r"(c),
      [l0] "=&r"(l0), [l1] "=&r"(l1), [l2] "=&r"(l2),
      [h0] "=&r"(h0), [h1] "=&r"(h1), [h2] "=&r"(h2)
    : [x] "r"(x)
    : "rax", "rdx", "cc", "memory");
  return c;
}
// r = a * x + c, in the same way but for r
inline Limb mulFours(Limb *r, const Limb *a, size_t n, Limb x, Limb c) {
  Limb l0, l1, l2, h0, h1, h2;
  __asm__ volatile(R"(
    shrq  $2, %[n]
  1:
    # the products of four limbs of a: h0:l0, h1:l1, h2:l2 and rdx:rax
    movq  (%[a]), %%rax
    mulq  %[x]
    movq  %%rax, %[l0]
    movq  %%rdx, %[h0]

    movq  8(%[a]), %%rax
    mulq  %[x]
    movq  %%rax, %[l1]
    movq  %%rdx, %[h1]

    movq  16(%[a]), %%rax
    mulq  %[x]
    movq  %%rax, %[l2]
    movq  %%rdx, %[h2]

    movq  24(%[a]), %%rax
    mulq  %[x]

    # c and the upper halves to the lower ones: rdx:rax:l2:l1:l0 = a * x + c
    addq  %[c], %[l0]
    adcq  %[h0], %[l1]
    adcq  %[h1], %[l2]
    adcq  %[h2], %%rax
    adcq  $0, %%rdx

    movq  %[l0], (%[r])
    movq  %[l1], 8(%[r])
    movq  %[l2], 16(%[r])
    movq  %%rax, 24(%[r])
    movq  %%rdx, %[c]

    leaq  32(%[a]), %[a]
    leaq  32(%[r]), %[r]
    decq  %[n]
    jnz   1b
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [n] "+&r"(n), [c] "+&r"(c),
      [l0] "=&r"(l0), [l1] "=&r"(l1), [l2] "=&r"(l2),
      [h0] "=&r"(h0), [h1] "=&r"(h1), [h2] "=&r"(h2)
    : [x] "r"(x)
    : "rax", "rdx", "cc", "memory");
  return c;
}
// r -= a * x + c, in the same way
inline Limb subMulFours(Limb *r, const Limb *a, size_t n, Limb x, Limb c) {
  Limb l0, l1, l2, h0, h1, h2;
  __asm__ volatile(R"(
    shrq  $2, %[n]
  1:
    # the products of four limbs of a: h0:l0, h1:l1, h2:l2 and rdx:rax
    movq  (%[a]), %%rax
    mulq  %[x]
    movq  %%rax, %[l0]
    movq  %%rdx, %[h0]

    movq  8(%[a]), %%rax
    mulq  %[x]
    movq  %%rax, %[l1]
    movq  %%rdx, %[h1]

    movq  16(%[a]), %%rax
    mulq  %[x]
    movq  %%rax, %[l2]
    movq  %%rdx, %[h2]

    movq  24(%[a]), %%rax
    mulq  %[x]

    # c and the upper halves to the lower ones: rdx:rax:l2:l1:l0 = a * x + c
    addq  %[c], %[l0]
    adcq  %[h0], %[l1]
    adcq  %[h1], %[l2]
    adcq  %[h2], %%rax
    adcq  $0, %%rdx

    # four limbs of r, in h0, h1, h2 and c
    movq  (%[r]), %[h0]
    movq  8(%[r]), %[h1]
    movq  16(%[r]), %[h2]
    movq  24(%[r]), %[c]
    # that sum from them; the borrow into rdx
    subq  %[l0], %[h0]
    sbbq  %[l1], %[h1]
    sbbq  %[l2], %[h2]
    sbbq  %%rax, %[c]
    adcq  $0, %%rdx

    movq  %[h0], (%[r])
    movq  %[h1], 8(%[r])
    movq  %[h2], 16(%[r])
    movq  %[c], 24(%[r])
    movq  %%rdx, %[c]

    leaq  32(%[a]), %[a]
    leaq  32(%[r]), %[r]
    decq  %[n]
    jnz   1b
  )"
    : [r] "+&r"(r), [a] "+&r"(a), [n] "+&r"(n), [c] "+&r"(c),
      [l0] "=&r"(l0), [l1] "=&r"(l1), [l2] "=&r"(l2),
      [h0] "=&r"(h0), [h1] "=&r"(h1), [h2] "=&r"(h2)
    : [x] "r"(x)
    : "rax", "rdx", "cc", "memory");
  return c;
}
#endif
const bool Fours = true;
#else
// Never called: the loops in C++ do all limbs
const bool Fours = false;
inline Limb addFours(Limb *, const Limb *, const Limb *, size_t, Limb c) { return c; }
inline Limb subFours(Limb *, const Limb *, const Limb *, size_t, Limb c) { return c; }
inline Limb mulFours(Limb *, const Limb *, size_t, Limb, Limb c) { return c; }
inline Limb addMulFours(Limb *, const Limb *, size_t, Limb, Limb c) { return c; }
inline Limb subMulFours(Limb *, const Limb *, size_t, Limb, Limb c) { return c; }
#endif
// So many of n limbs are done one by one, the lowest; the others by the loops above
inline size_t single(size_t n) { return Fours ? n % 4 : n; }

inline Limb addN(Limb *r, const Limb *a, const Limb *b, size_t n) { // the carry
  Limb c = 0;
  size_t m = single(n);
  for (size_t i = 0; i < m; ++i) {
    Wide s = (Wide)a[i] + b[i] + c;
    r[i] = (Limb)s;
    c = (Limb)(s >> 64);
  }
  return m < n ? addFours(r + m, a + m, b + m, n - m, c) : c;
}
inline Limb subN(Limb *r, const Limb *a, const Limb *b, size_t n) { // the borrow
  Limb c = 0;
  size_t m = single(n);
  for (size_t i = 0; i < m; ++i) {
    Wide s = (Wide)a[i] - b[i] - c;
    r[i] = (Limb)s;
    c = (Limb)(s >> 64) & 1;
  }
  return m < n ? subFours(r + m, a + m, b + m, n - m, c) : c;
}
inline void carryInto(Limb *r, Limb c) { // r has room
  for (; c; ++r) {
    *r += c;
    c = *r < c;
  }
}
inline Limb mulN(Limb *r, const Limb *a, size_t n, Limb x) { // r = a * x; the limb above
  Limb c = 0;
  size_t m = single(n);
  for (size_t i = 0; i < m; ++i) {
    Wide s = (Wide)a[i] * x + c;
    r[i] = (Limb)s;
    c = (Limb)(s >> 64);
  }
  return m < n ? mulFours(r + m, a + m, n - m, x, c) : c;
}
inline Limb addMul(Limb *r, const Limb *a, size_t n, Limb x) { // r += a * x; the limb above
  Limb c = 0;
  size_t m = single(n);
  for (size_t i = 0; i < m; ++i) {
    Wide s = (Wide)a[i] * x + r[i] + c;
    r[i] = (Limb)s;
    c = (Limb)(s >> 64);
  }
  return m < n ? addMulFours(r + m, a + m, n - m, x, c) : c;
}
inline Limb subMul(Limb *r, const Limb *a, size_t n, Limb x) { // r -= a * x; what is missing above
  Limb c = 0;
  size_t m = single(n);
  for (size_t i = 0; i < m; ++i) {
    Wide p = (Wide)a[i] * x + c;
    Limb low = (Limb)p;
    c = (Limb)(p >> 64) + (r[i] < low);
    r[i] -= low;
  }
  return m < n ? subMulFours(r + m, a + m, n - m, x, c) : c;
}

// r = a * b, of an + bn limbs; r is neither
inline void mulSchool(Limb *r, const Limb *a, size_t an, const Limb *b, size_t bn) {
  r[an] = mulN(r, a, an, b[0]);
  for (size_t j = 1; j < bn; ++j) {
    r[an + j] = addMul(r + j, a, an, b[j]);
  }
}
inline void squareSchool(Limb *r, const Limb *a, size_t n) { // the products of two different limbs count twice
  std::fill(r, r + 2 * n, 0);
  for (size_t i = 0; i + 1 < n; ++i) {
    r[n + i] = addMul(r + 2 * i + 1, a + i + 1, n - i - 1, a[i]);
  }
  Limb top = 0, c = 0;
  for (size_t i = 0; i < n; ++i) {
    Limb x = r[2 * i], y = r[2 * i + 1];
    Wide p = (Wide)a[i] * a[i], s = (Wide)(x << 1 | top) + (Limb)p + c;
    r[2 * i] = (Limb)s;
    s = (Wide)(y << 1 | x >> 63) + (Limb)(p >> 64) + (Limb)(s >> 64);
    r[2 * i + 1] = (Limb)s;
    c = (Limb)(s >> 64);
    top = y >> 63;
  }
}

// Is a transform faster than Toom-Cook 3, for an >= bn limbs? Its time grows in steps, with its length N, about as
// N log N; the other one's as an bn^0.465. The factors are measured, for squares too
inline bool transformed(size_t an, size_t bn) {
  if (bn < TransformFrom) {
    return false;
  }
  double limit = (double)an * pow((double)bn, 0.465);
#ifdef EDOXA_FP_TRANSFORM
  if (transform_fp::fits(an, bn)) { // for an = bn from about 900 on
    double n = (double)transform_fp::length(an, bn);
    return n * log2(n) * 0.92 < limit;
  }
#endif
  double n = (double)transform::length(an, bn, transform::digitBits(bn)); // from about 5000 to 6000 on, without the fast loops 1100
  return n * log2(n) * OldTransform < limit;
}
inline void mulTransform(Limb *r, const Limb *a, size_t an, const Limb *b, size_t bn) {
#ifdef EDOXA_FP_TRANSFORM
  if (transform_fp::fits(an, bn)) {
    transform_fp::product(r, a, an, b, bn);
    return;
  }
#endif
  transform::product(r, a, an, b, bn);
}

inline size_t roomFor(size_t n) { return 6 * n + 400; }

inline void mulN(Limb *r, const Limb *a, const Limb *b, size_t n, Limb *t);
inline void mulAny(Limb *r, const Limb *a, size_t an, const Limb *b, size_t bn, Limb *t);

// The polynomial x0 + x1 X + x2 X^2, of parts with k, k and h <= k limbs, at 1, at -1 without its sign, and at 2: k limbs
// each at p, p + k and p + 2k, and the limbs above them in top. Is the value at -1 below 0?
inline bool toomValues(Limb *p, Limb *top, const Limb *x, size_t k, size_t h) {
  const Limb *x1 = x + k, *x2 = x + 2 * k;
  Limb *m = p + k, *d = p + 2 * k;
  auto addTop = [&](Limb *r, const Limb *y) { // r = y + x2, y of k limbs
    Limb c = addN(r, y, x2, h);
    for (size_t i = h; i < k; ++i) {
      r[i] = y[i] + c;
      c = r[i] < c;
    }
    return c;
  };
  Limb cs = addTop(d, x); // x0 + x2
  bool minus = !cs && cmpN(d, x1, k) < 0;
  top[1] = minus ? subN(m, x1, d, k) : cs - subN(m, d, x1, k);
  top[0] = cs + addN(p, d, x1, k);
  Limb c = top[0] + addTop(d, p); // the value at 2 is 2 (x0 + x1 + 2 x2) - x0
  c = 2 * c + (d[k - 1] >> 63);
  for (size_t i = k; --i;) {
    d[i] = d[i] << 1 | d[i - 1] >> 63;
  }
  d[0] <<= 1;
  top[2] = c - subN(d, d, x, k);
  return minus;
}

// Toom-Cook 3: the numbers are polynomials with three parts, their product one with five, c0 to c4, found from its values
// at 0, 1, -1, 2 and infinity (M. Bodrato, Towards optimal Toom-Cook multiplication, 2007). a, of an limbs, is not shorter
// than b, which has a third part too: bn > 2 toomPart(an). t has roomFor(an)
inline size_t toomPart(size_t n) { return (n + 2) / 3; }
inline void mulToom(Limb *r, const Limb *a, size_t an, const Limb *b, size_t bn, Limb *t) {
  size_t k = toomPart(an), ha = an - 2 * k, hb = bn - 2 * k, w = 2 * k + 1;
  Limb *p = t, *q = a == b ? p : t + 3 * k, *v = t + 6 * k, *rest = v + 3 * w; // the values of a, of b, of the product
  Limb pt[3], qt[3];
  bool minus = toomValues(p, pt, a, k, ha);
  if (a == b) {
    std::copy(pt, pt + 3, qt);
    minus = false;
  } else {
    minus = toomValues(q, qt, b, k, hb) != minus;
  }
  for (size_t i = 0; i < 3; ++i) {
    Limb *u = v + i * w, *x = p + i * k, *y = q + i * k;
    mulN(u, x, y, k, rest);
    u[2 * k] = pt[i] * qt[i] + (qt[i] ? addMul(u + k, x, k, qt[i]) : 0);
    u[2 * k] += pt[i] ? addMul(u + k, y, k, pt[i]) : 0;
  }
  mulN(r, a, b, k, rest);
  mulAny(r + 4 * k, a + 2 * k, ha, b + 2 * k, hb, rest);
  // All modulo B^w: c1 + c3 = (v1 - v-1) / 2, s = c1 + c2 + c3 + c4 = v1 - c0, c3 = ((v2 - v-1) / 3 - s - 4 c4) / 2
  Limb *v1 = v, *vm = v + w, *v2 = v + 2 * w, *c2 = r + 2 * k;
  const Limb *c0 = r, *c4 = r + 4 * k;
  auto less = [w](Limb *to, const Limb *x, const Limb *y, size_t n) { // to = x - y, y of n limbs
    Limb c = subN(to, x, y, n);
    for (size_t i = n; i < w; ++i) {
      Limb z = x[i];
      to[i] = z - c;
      c = z < c;
    }
  };
  auto half = [w](Limb *x) {
    for (size_t i = 0; i + 1 < w; ++i) {
      x[i] = x[i] >> 1 | x[i + 1] << 63;
    }
    x[w - 1] >>= 1;
  };
  size_t h4 = ha + hb;
  if (minus) {
    addN(v2, v2, vm, w);
    addN(vm, v1, vm, w);
  } else {
    subN(v2, v2, vm, w);
    subN(vm, v1, vm, w);
  }
  half(vm);
  Limb third = 0; // the inverse of 3 is -(B^w - 1) / 3
  for (size_t i = 0; i < w; ++i) {
    Wide y = (Wide)v2[i] * 0x5555555555555555;
    Limb low = (Limb)y, under = third < low;
    v2[i] = third - low;
    third = v2[i] - (Limb)(y >> 64) - under;
  }
  less(v1, v1, c0, 2 * k);
  subN(v2, v2, v1, w);
  Limb c = subMul(v2, c4, h4, 4);
  for (size_t i = h4; c && i < w; ++i) {
    Limb z = v2[i];
    v2[i] = z - c;
    c = z < c;
  }
  half(v2);
  subN(v1, v1, vm, w);
  less(v1, v1, c4, h4); // c2
  subN(vm, vm, v2, w); // c1
  std::copy(v1, v1 + 2 * k, c2);
  Limb top = v1[2 * k];
  const Limb *c1 = vm, *c3 = v2;
  carryInto(r + 4 * k, top); // c2 has w limbs too
  carryInto(r + k + w, addN(r + k, r + k, c1, w));
  size_t l = std::min(w, k + ha + hb);
  c = addN(r + 3 * k, r + 3 * k, c3, l);
  if (3 * k + l < an + bn) {
    carryInto(r + 3 * k + w, c);
  }
}

// r = a * b, both of n limbs; r is neither. t has roomFor(n). Karatsuba: with a = a1 B + a0 and b = b1 B + b0,
// the middle a1 b0 + a0 b1 is a1 b1 + a0 b0 - (a0 - a1) (b0 - b1). If a and b are the same place, all are squares
inline void mulN(Limb *r, const Limb *a, const Limb *b, size_t n, Limb *t) {
  if (n < (a == b ? SquareFrom : KaratsubaFrom)) {
    if (a == b) {
      squareSchool(r, a, n);
    } else {
      mulSchool(r, a, n, b, n);
    }
    return;
  }
  if (transformed(n, n)) {
    mulTransform(r, a, n, b, n);
    return;
  }
  if (n >= ToomFrom) {
    mulToom(r, a, n, b, n, t);
    return;
  }
  size_t l = (n + 1) / 2, h = n - l; // the lower half is as long or one longer
  auto difference = [&](Limb *d, const Limb *x) { // |x0 - x1|; is x0 < x1?
    const Limb *x1 = x + l;
    bool less = (h == l || !x[l - 1]) && cmpN(x, x1, h) < 0;
    Limb c = less ? subN(d, x1, x, h) : subN(d, x, x1, h);
    if (h < l) {
      d[h] = less ? 0 : x[h] - c;
    }
    return less;
  };
  bool minus = difference(r, a);
  if (a == b) {
    mulN(t, r, r, l, t + 2 * l);
    minus = false;
  } else {
    minus = difference(r + l, b) != minus;
    mulN(t, r, r + l, l, t + 2 * l);
  }
  Limb *m = t + 2 * l;
  mulN(r, a, b, l, m);
  mulN(r + 2 * l, a + l, a == b ? a + l : b + l, h, m);
  std::copy(r, r + 2 * l, m);
  m[2 * l] = 0;
  carryInto(m + 2 * h, addN(m, m, r + 2 * l, 2 * h));
  if (minus) {
    m[2 * l] += addN(m, m, t, 2 * l);
  } else {
    m[2 * l] -= subN(m, m, t, 2 * l);
  }
  size_t k = std::min(2 * l + 1, 2 * n - l); // a limb beyond the end is 0
  Limb c = addN(r + l, r + l, m, k);
  if (l + k < 2 * n) {
    carryInto(r + l + k, c);
  }
}

// r = a * b, of an + bn limbs; r is neither. t has roomFor(the shorter one and half of it), or of the longer one if that is less
inline void mulAny(Limb *r, const Limb *a, size_t an, const Limb *b, size_t bn, Limb *t) {
  if (an < bn) {
    std::swap(a, b);
    std::swap(an, bn);
  }
  if (an == bn) {
    mulN(r, a, b, an, t);
  } else if (bn < KaratsubaFrom) {
    mulSchool(r, a, an, b, bn);
  } else if (transformed(an, bn)) {
    mulTransform(r, a, an, b, bn);
  } else if (bn >= ToomFrom && bn > 2 * toomPart(an)) {
    mulToom(r, a, an, b, bn, t);
  } else { // the longer one in pieces
    std::fill(r, r + an + bn, 0);
    std::vector<Limb> p(2 * bn);
    for (size_t i = 0; i < an; i += bn) {
      size_t n = std::min(bn, an - i);
      mulAny(p.data(), a + i, n, b, bn, t);
      Limb c = addN(r + i, r + i, p.data(), n + bn);
      if (i + n < an) {
        carryInto(r + i + n + bn, c);
      }
    }
  }
}

// Division by d, whose highest bit is set, with the inverse v = (B^2 - 1) / d - B (N. Möller and T. Granlund, Improved
// division by invariant integers, 2011). u1 < d
inline Limb inverseOf(Limb d) { return (Limb)((((Wide)~d << 64) | ~(Limb)0) / d); }
inline Limb divLimb(Limb u1, Limb u0, Limb d, Limb v, Limb &rest) {
  Wide q = (Wide)v * u1 + (((Wide)u1 << 64) | u0);
  Limb q1 = (Limb)(q >> 64) + 1, r = u0 - q1 * d;
  if (r > (Limb)q) {
    --q1;
    r += d;
  }
  if (r >= d) {
    ++q1;
    r -= d;
  }
  rest = r;
  return q1;
}

// u, of n + m limbs, by v, of n >= 2, the highest bit set: the quotient of m limbs in q, the rest in the lower n limbs
// of u, 0 above it. The upper n limbs of u are less than v. (Knuth, volume 2, algorithm D)
inline void divSchool(Limb *q, Limb *u, const Limb *v, size_t n, size_t m) {
  Limb d = v[n - 1], d2 = v[n - 2], inv = inverseOf(d);
  for (size_t j = m; j--;) {
    Limb u2 = u[j + n], u1 = u[j + n - 1], qh, r;
    bool over = false; // r is more than a limb: qh is right
    if (u2 >= d) {
      qh = ~(Limb)0;
      r = u1 + d;
      over = r < d;
    } else {
      qh = divLimb(u2, u1, d, inv, r);
    }
    while (!over && (Wide)qh * d2 > (((Wide)r << 64) | u[j + n - 2])) {
      --qh;
      r += d;
      over = r < d;
    }
    Limb c = subMul(u + j, v, n, qh);
    u[j + n] = u2 - c;
    if (u2 < c) { // qh was one too large
      --qh;
      u[j + n] += addN(u + j, u + j, v, n);
    }
    q[j] = qh;
  }
}

// The same with m = n, and by halves (C. Burnikel and J. Ziegler, Fast recursive division, 1998). t has 2n + roomFor(n)
inline void divHalves(Limb *q, Limb *u, const Limb *v, size_t n, Limb *t) {
  if (n % 2 || n < DivideFrom) {
    divSchool(q, u, v, n, n);
    return;
  }
  size_t h = n / 2;
  const Limb *v1 = v + h;
  for (int i = 1; i >= 0; --i) { // h limbs of q: a, of 3h limbs, by v
    Limb *a = u + (size_t)i * h, *p = q + (size_t)i * h;
    int64_t above = 0; // of the rest
    if (cmpN(a + n, v1, h) < 0) {
      divHalves(p, a + h, v1, h, t);
    } else { // equal: the quotient would need one limb more
      std::fill(p, p + h, ~(Limb)0);
      std::fill(a + n, a + n + h, 0);
      above = (int64_t)addN(a + h, a + h, v1, h);
    }
    mulN(t, p, v, h, t + n);
    above -= (int64_t)subN(a, a, t, n);
    while (above < 0) {
      for (size_t k = 0; !p[k]--; ++k) {
      }
      above += (int64_t)addN(a, a, v, n);
    }
  }
}

// --- Division by Newton's method ---
//
// What is said here of errors and lengths is proved for a model in proofs/EdoxaProofs/Newton.lean: change both together
//
// B = 2^64. Most products here are taken modulo B^L - 1, with L little more than the length of what is not known of them: that
// takes a transform of half the length of the whole product. C is `Cyclic` of one of the two transforms. A number of L limbs
// stands for its rest modulo B^L - 1; if its highest bit is set for a negative one, whose amount is then its complement

inline void borrowFrom(Limb *r, Limb c) { // r is large enough
  for (; c; ++r) {
    c = !(*r)--;
  }
}
// x, of k + 1 limbs, with |d x - B^2k| <= 2 B^k, for d of k limbs, the highest bit set.
//
// Let x1 be this for the upper h limbs d1 of d, and e = d x1 - B^(k+h). With d = d1 B^(k-h) + d0,
//   |e| <= 2 B^h B^(k-h) + d0 x1 < 2 B^k + B^(k-h) (2 B^h + 4) < 5 B^k,
// so L = k + 3 limbs are enough for it. Newton's step is x = x1 B^(k-h) - x1 e / B^2h. Its own error is
// 2 (5 B^(k-h))^2 / B^k = 50 B^(k-2h) <= 50 / B, that from leaving out the lower k - h limbs of e less than
// B^(k-h) x1 / B^2h < 3 / B, and that from rounding down less than 1: x is B^2k / d but for 1 + 53 / B, and d < B^k
template <class C> std::vector<Limb> inverseNewton(const Limb *d, size_t k);

// u, of n + m limbs, by v, as divSchool, but by blocks of up to k <= n limbs of the quotient. With the inverse x of the upper k
// limbs of v, and u1, what u has above n limbs, x u1 / B^k is the block of the quotient but for less than 7: 2 for the rest
// of u, 2 for that of v, 4 for the error of x, 1 for rounding, and not all of these in the same direction. So the
// rest is below 8 B^n, and n + 1 limbs are enough for it
template <class C> void divNewton(Limb *q, Limb *u, const Limb *v, size_t n, size_t m, size_t k) {
  std::vector<Limb> x = inverseNewton<C>(v + n - k, k);
  const C high(2 * k + 1, k + 1), low(n + 1, k);
  const size_t L = low.limbs;
  const auto ofX = high.image(x.data(), k + 1), ofV = low.image(v, n);
  std::vector<Limb> t(high.limbs + C::Room), p(L + C::Room), s(L);
  for (size_t at = m; at;) {
    size_t l = at % k ? at % k : k;
    at -= l;
    Limb *w = u + at, *b = q + at; // n + l limbs of u, less than v B^l
    auto image = high.image(w + n, l);
    high.product(t.data(), image, ofX);
    std::copy(t.begin() + (ptrdiff_t)k, t.begin() + (ptrdiff_t)(k + l), b);
    if (t[k + l]) { // more than l limbs
      std::fill(b, b + l, ~(Limb)0);
    }
    image = low.image(b, l);
    low.product(p.data(), image, ofV);
    size_t part = std::min(L, n + l), over = n + l - part; // s = w - b v
    std::fill(std::copy(w, w + part, s.begin()), s.end(), 0);
    if (over && addN(s.data(), s.data(), w + L, over)) {
      size_t i = over;
      while (i < L && !++s[i]) {
        ++i;
      }
      if (i == L) {
        carryInto(s.data(), 1);
      }
    }
    borrowFrom(s.data(), subN(s.data(), s.data(), p.data(), L));
    bool negative = s[L - 1] >> 63;
    if (negative) {
      for (size_t i = 0; i <= n; ++i) {
        s[i] = ~s[i];
      }
    }
    while (s[n] || cmpN(s.data(), v, n) >= 0) {
      s[n] -= subN(s.data(), s.data(), v, n);
      negative ? borrowFrom(b, 1) : carryInto(b, 1);
    }
    if (negative && std::any_of(s.begin(), s.begin() + (ptrdiff_t)n, [](Limb x) { return x != 0; })) {
      subN(s.data(), v, s.data(), n);
      borrowFrom(b, 1);
    }
    std::fill(std::copy(s.begin(), s.begin() + (ptrdiff_t)n, w), w + n + l, 0);
  }
}

// --- On numbers ---

inline Mag shiftLeft(const Mag &a, size_t by) {
  if (a.empty()) {
    return {};
  }
  size_t limbs = by / 64, bits = by % 64;
  Mag r(limbs + a.size() + 1);
  if (!bits) {
    std::copy(a.begin(), a.end(), r.begin() + (ptrdiff_t)limbs);
  } else {
    Limb c = 0;
    for (size_t i = 0; i < a.size(); ++i) {
      r[limbs + i] = a[i] << bits | c;
      c = a[i] >> (64 - bits);
    }
    r.back() = c;
  }
  trim(r);
  return r;
}
inline Mag shiftRight(const Mag &a, size_t by) {
  size_t limbs = by / 64, bits = by % 64;
  if (limbs >= a.size()) {
    return {};
  }
  Mag r(a.begin() + (ptrdiff_t)limbs, a.end());
  if (bits) {
    for (size_t i = 0; i < r.size(); ++i) {
      r[i] = r[i] >> bits | (i + 1 < r.size() ? r[i + 1] << (64 - bits) : 0);
    }
  }
  trim(r);
  return r;
}
// Is one of the lowest bits set?
inline bool anyBelow(const Mag &a, size_t bits) {
  for (size_t i = 0; i < a.size() && i < bits / 64; ++i) {
    if (a[i]) {
      return true;
    }
  }
  return bits / 64 < a.size() && (a[bits / 64] & (((Limb)1 << bits % 64) - 1));
}
inline Mag lowest(const Mag &a, size_t bits) { // a mod 2^bits
  Mag r(a.begin(), a.begin() + (ptrdiff_t)std::min(a.size(), (bits + 63) / 64));
  if (bits % 64 && r.size() > bits / 64) {
    r.back() &= ((Limb)1 << bits % 64) - 1;
  }
  trim(r);
  return r;
}

inline int cmpMag(const Mag &a, const Mag &b) {
  return a.size() != b.size() ? (a.size() < b.size() ? -1 : 1) : cmpN(a.data(), b.data(), a.size());
}
inline Mag addMag(const Mag &a, const Mag &b) {
  const Mag &x = a.size() < b.size() ? b : a, &y = a.size() < b.size() ? a : b;
  Mag r(x);
  r.push_back(0);
  carryInto(r.data() + y.size(), addN(r.data(), r.data(), y.data(), y.size()));
  trim(r);
  return r;
}
inline Mag subMag(const Mag &a, const Mag &b) { // a >= b
  Mag r(a);
  Limb c = subN(r.data(), r.data(), b.data(), b.size());
  for (size_t i = b.size(); c; ++i) {
    c = !r[i]--;
  }
  trim(r);
  return r;
}
inline Mag mulMag(const Mag &a, const Mag &b) {
  if (a.empty() || b.empty()) {
    return {};
  }
  Mag r(a.size() + b.size()), t;
  size_t i = 0, j = 0; // zeros below, as in powers of 2, are only counted
  while (!a[i]) {
    ++i;
  }
  while (!b[j]) {
    ++j;
  }
  size_t an = a.size() - i, bn = b.size() - j, n = std::min(an, bn);
  if (n >= KaratsubaFrom) {
    t.resize(roomFor(std::min(std::max(an, bn), n + n / 2)));
  }
  mulAny(r.data() + i + j, a.data() + i, an, b.data() + j, bn, t.data());
  trim(r);
  return r;
}

// q = a / d for n limbs, unless q is null; the remainder. q may be a
inline Limb divByLimb(Limb *q, const Limb *a, size_t n, Limb d) {
  int s = __builtin_clzll(d);
  Limb r = s && n ? a[n - 1] >> (64 - s) : 0, v = inverseOf(d << s);
  for (size_t i = n; i--;) {
    Limb x = s ? a[i] << s | (i ? a[i - 1] >> (64 - s) : 0) : a[i];
    Limb y = divLimb(r, x, d << s, v, r);
    if (q) {
      q[i] = y;
    }
  }
  return r >> s;
}
inline Limb divSmall(Mag &a, Limb d) { // a /= d; the remainder
  Limb r = divByLimb(a.data(), a.data(), a.size(), d);
  trim(a);
  return r;
}

// a = q * b + r for a quotient of one limb, as most steps of Euclid's algorithm have it, with nothing shifted or made: a has an
// limbs, n or n + 1, b has n >= 2, the highest not 0; r gets n, and is neither. False, and nothing done, if q may need more.
// The two upper limbs of the shifted b against the three of a, as in divSchool: q is right or one too large
inline bool divToLimb(Limb *r, const Limb *a, size_t an, const Limb *b, size_t n, Limb &q) {
  const int s = __builtin_clzll(b[n - 1]);
  auto shifted = [s](const Limb *x, size_t i) { return s ? x[i] << s | (i ? x[i - 1] >> (64 - s) : 0) : x[i]; };
  const Limb top = an > n ? a[n] : 0, d = shifted(b, n - 1), d2 = shifted(b, n - 2);
  if (s && top >> (64 - s)) {
    return false;
  }
  const Limb u2 = s ? top << s | a[n - 1] >> (64 - s) : top;
  if (u2 >= d) {
    return false;
  }
  const Wide u = (Wide)u2 << 64 | shifted(a, n - 1);
  Limb qh;
  if (u2 < (Limb)1 << 20) { // a small one: 64 bits by at least 44, at most one too large
    const int k = u2 ? 64 - __builtin_clzll(u2) : 0;
    qh = (Limb)(u >> k) / (d >> k);
    qh -= (Wide)qh * d > u;
  } else {
    qh = (Limb)(u / d);
  }
  Wide rest = u - (Wide)qh * d;
  while (!(rest >> 64) && (Wide)qh * d2 > (rest << 64 | shifted(a, n - 2))) {
    --qh;
    rest += d;
  }
  std::copy(a, a + n, r);
  if (top < subMul(r, b, n, qh)) {
    --qh;
    addN(r, r, b, n);
  }
  q = qh;
  return true;
}

// The time of divNewton in blocks of k limbs, in products of the length N of a transform and log N: 5 transforms for each step of
// the inverse, so 10 of the length k, and 4 for each block, of the lengths 2k and n
inline double newtonTime(size_t n, size_t m, size_t k) {
  auto time = [](size_t limbs, size_t shorter) {
#ifdef EDOXA_FP_TRANSFORM
    if (transform_fp::Cyclic::fits(limbs, shorter)) {
      double l = (double)transform_fp::length(limbs, 1);
      return l * log2(l);
    }
#endif
    double l = (double)transform::Cyclic::length(limbs, transform::digitBits(shorter));
    return l * log2(l) * OldTransform / 0.92;
  };
  double blocks = (double)((m + k - 1) / k);
  return 10 * time(k + 3, k / 2 + 2) + (1 + 2 * blocks) * (time(2 * k + 1, k + 1) + time(n + 1, k));
}
// The best length of the blocks, or 0 if division by halves is faster, for a quotient of m limbs and a divisor of n. The time of
// the latter is in the same measure about 6.9 m n^0.465, with the fast loops and without, and with both transforms
inline size_t newtonBlock(size_t n, size_t m) {
  if (std::min(n, m) < NewtonFrom) {
    return 0;
  }
  size_t best = 0;
  double least = 0;
  for (size_t first = (m + n - 1) / n, j = first; j < first + 8; ++j) {
    size_t k = (m + j - 1) / j;
    double t = newtonTime(n, m, k);
    if (!best || t < least) {
      best = k;
      least = t;
    }
  }
  return least < 6.9 * (double)m * pow((double)n, 0.465) ? best : 0;
}

// a = q * b + r, r < b. q and r are neither a nor b
inline void divMag(const Mag &a, const Mag &b, Mag &q, Mag &r) {
  if (cmpMag(a, b) < 0) {
    q.clear();
    r = a;
    return;
  }
  size_t n = b.size(), m = a.size() - n + 1; // limbs of q, or one less
  if (n == 1) {
    q = a;
    r = ofLimb(divSmall(q, b[0]));
    return;
  }
  size_t s = (size_t)__builtin_clzll(b.back());
  if (m >= DivideFrom && m < n && s) { // or the upper limbs of b would tell too little
    divMag(shiftLeft(a, s), shiftLeft(b, s), q, r);
    r = shiftRight(r, s);
    return;
  }
  if (m >= DivideFrom && m < n) { // the upper 2m limbs by the upper m, then the rest of b is taken into account
    size_t k = n - m;
    auto above = [k](const Mag &x) { return Mag(x.begin() + (ptrdiff_t)k, x.end()); };
    Mag rest;
    divMag(above(a), above(b), q, rest);
    r = lowest(a, 64 * k); // now r = rest * B^k + a mod B^k
    if (!rest.empty()) {
      r.resize(k);
      r.append(rest.begin(), rest.end());
    }
    Mag p = mulMag(q, lowest(b, 64 * k));
    while (cmpMag(r, p) < 0) {
      q = subMag(q, {1});
      r = addMag(r, b);
    }
    r = subMag(r, p);
    return;
  }
  const size_t k = newtonBlock(n, m);
  if (n < DivideFrom || m < DivideFrom || k) {
    Mag v = shiftLeft(b, s);
    r = shiftLeft(a, s);
    r.resize(a.size() + 1);
    q.clear();
    q.resize(m);
    if (!k) {
      divSchool(q.data(), r.data(), v.data(), n, m);
#ifdef EDOXA_FP_TRANSFORM
    } else if (transform_fp::Cyclic::fits(n + 1, k + 1)) {
      divNewton<transform_fp::Cyclic>(q.data(), r.data(), v.data(), n, m, k);
#endif
    } else {
      divNewton<transform::Cyclic>(q.data(), r.data(), v.data(), n, m, k);
    }
  } else { // b with zeros below, so that its length can be halved often; a in pieces of that length
    size_t unit = 1;
    while (n / unit >= DivideFrom) {
      unit *= 2;
    }
    size_t len = (n + unit - 1) / unit * unit;
    s += 64 * (len - n);
    Mag v = shiftLeft(b, s), t(2 * len + roomFor(len));
    r = shiftLeft(a, s);
    size_t extra = (r.size() - len) % len, at = r.size() - len - extra; // the first piece of q has only extra limbs
    q.clear();
    q.resize(at + len + 1);
    if (!extra) { // or none, but perhaps a 1
      if (cmpN(r.data() + at, v.data(), len) >= 0) {
        subN(r.data() + at, r.data() + at, v.data(), len);
        q[at] = 1;
      }
    } else if (extra < len / 4 * 3) {
      Mag q1, r1;
      divMag(Mag(r.begin() + (ptrdiff_t)at, r.end()), v, q1, r1);
      std::copy(q1.begin(), q1.end(), q.begin() + (ptrdiff_t)at);
      std::fill(std::copy(r1.begin(), r1.end(), r.begin() + (ptrdiff_t)at), r.end(), 0);
    } else {
      r.resize(at + 2 * len);
      divHalves(q.data() + at, r.data() + at, v.data(), len, t.data());
    }
    for (size_t i = at / len; i--;) {
      divHalves(q.data() + i * len, r.data() + i * len, v.data(), len, t.data());
    }
  }
  trim(q);
  trim(r);
  r = shiftRight(r, s);
}

template <class C> std::vector<Limb> inverseNewton(const Limb *d, size_t k) {
  if (k < InverseFrom) {
    Mag power(2 * k + 1), q, r;
    power.back() = 1;
    divMag(power, Mag(d, d + k), q, r);
    q.resize(k + 1);
    return {q.begin(), q.end()};
  }
  const size_t h = k / 2 + 1, l = k - h;
  std::vector<Limb> x1 = inverseNewton<C>(d + l, h), x(k + 1);
  const C c(k + 3, h + 1);
  const size_t L = c.limbs;
  const auto ofX1 = c.image(x1.data(), h + 1);
  std::vector<Limb> e(L + C::Room), p(L + C::Room);
  auto image = c.image(d, k);
  c.product(e.data(), image, ofX1);
  size_t i = (k + h) % L; // less B^(k+h), around the end
  while (!e[i]--) {
    i = i + 1 == L ? 0 : i + 1;
  }
  bool negative = e[L - 1] >> 63;
  if (negative) {
    for (i = l; i <= k; ++i) {
      e[i] = ~e[i];
    }
  }
  image = c.image(e.data() + l, h + 1);
  c.product(p.data(), image, ofX1); // all of it, of 2h + 1 limbs
  std::copy(x1.begin(), x1.end(), x.begin() + (ptrdiff_t)l);
  const Limb *by = p.data() + (2 * h - l);
  if (negative) {
    carryInto(x.data() + l + 1, addN(x.data(), x.data(), by, l + 1));
  } else {
    borrowFrom(x.data() + l + 1, subN(x.data(), x.data(), by, l + 1));
  }
  return x;
}

inline size_t zerosBelow(const Mag &a) { // for a > 0: how often 2 divides it
  size_t i = 0;
  while (!a[i]) {
    ++i;
  }
  return i * 64 + (size_t)__builtin_ctzll(a[i]);
}
// For an odd a, by subtracting and halving (J. Stein, 1967): in one limb twice as fast as with remainders
inline Limb gcdOdd(Limb a, Limb b) {
  if (b) {
    b >>= __builtin_ctzll(b);
    while (a != b) {
      Limb d = a < b ? b - a : a - b;
      b = std::min(a, b);
      a = d >> __builtin_ctzll(d);
    }
  }
  return a;
}
// a x + b y, which is not negative, for x at least as long as y
inline Mag combined(int64_t a, const Mag &x, int64_t b, const Mag &y) {
  Mag r(x.size() + 1);
  __int128 c = 0;
  for (size_t i = 0; i < x.size(); ++i) { // below 2^127, since a and b have different signs and at most 62 bits
    Wide p = (Wide)((__int128)a * (__int128)x[i]) + (Wide)((__int128)b * (__int128)(i < y.size() ? y[i] : 0)) + (Wide)c;
    r[i] = (Limb)p;
    c = (__int128)p >> 64;
  }
  r.back() = (Limb)c;
  trim(r);
  return r;
}
// Powers of 2 are taken out first: they are the most common case, for bounds that were rounded. Then Euclid's steps are
// made on the 62 highest bits, as long as these tell the quotients, and many of them at once on the numbers (D. H. Lehmer,
// 1938; H. Cohen, A course in computational algebraic number theory, algorithm 1.3.7)
inline Mag gcdMag(Mag x, Mag y) {
  if (x.empty() || y.empty()) {
    return x.empty() ? y : x;
  }
  size_t k = zerosBelow(x), l = zerosBelow(y), twos = std::min(k, l);
  x = shiftRight(x, k);
  y = shiftRight(y, l);
  if (cmpMag(x, y) < 0) {
    x.swap(y);
  }
  Mag q, r;
  while (y.size() > 1) { // x >= y
    size_t bits = bitsOf(x);
    int64_t a = 1, b = 0, c = 0, d = 1;
    if (bitsOf(y) + 32 > bits) {
      auto top = [&](const Mag &z) {
        Mag t = shiftRight(z, bits - 62);
        return t.empty() ? 0 : (int64_t)t[0];
      };
      int64_t u = top(x), v = top(y);
      while (v + c && v + d) {
        int64_t p = (u + a) / (v + c);
        if (p != (u + b) / (v + d)) {
          break;
        }
        a = std::exchange(c, a - p * c);
        b = std::exchange(d, b - p * d);
        u = std::exchange(v, u - p * v);
      }
    }
    if (b) {
      r = combined(a, x, b, y);
      y = combined(c, x, d, y);
      x.swap(r);
    } else {
      divMag(x, y, q, r);
      x.swap(y);
      y.swap(r);
    }
  }
  if (!y.empty()) {
    x = {gcdOdd(y[0], divSmall(x, y[0]))};
  }
  return shiftLeft(x, twos);
}

// The whole part s of the square root, and r = a - s^2 (P. Zimmermann, Karatsuba square root, 1999). a = (h B + a1) B + a0
// with B = 2^k, and h, of at least 2k + 1 bits, has the root s1 >= B: then s1 B + (r1 B + a1) / (2 s1) is s or s + 1
inline Mag sqrtMag(const Mag &a, Mag &r) {
  size_t bits = bitsOf(a);
  if (bits <= 64) {
    Limb x = a.empty() ? 0 : a[0], s = (Limb)sqrt((double)x);
    while ((Wide)s * s > x) {
      --s;
    }
    while ((Wide)(s + 1) * (s + 1) <= x) {
      ++s;
    }
    r = ofLimb(x - s * s);
    return ofLimb(s);
  }
  size_t k = (bits - 1) / 4;
  if (k > 256) {
    k -= k % 64; // whole limbs
  }
  Mag r1, q, u, s1 = sqrtMag(shiftRight(a, 2 * k), r1);
  divMag(addMag(shiftLeft(r1, k), lowest(shiftRight(a, k), k)), shiftLeft(s1, 1), q, u);
  Mag s = addMag(shiftLeft(s1, k), q);
  r = addMag(shiftLeft(u, k), lowest(a, k));
  Mag p = mulMag(q, q);
  if (cmpMag(r, p) < 0) {
    r = addMag(r, shiftLeft(s, 1)); // r + 2s - 1 - q^2, and the 1 is taken off last: r may be 0
    s = subMag(s, {1});
    p = addMag(p, {1});
  }
  r = subMag(r, p);
  return s;
}

} // namespace mag
