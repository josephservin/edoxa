// Natural numbers of any size, for bigint.cc: rows of 64-bit digits ("limbs"), outside the heap.
// Nothing here knows of terms, so that it can be tested alone (tests/mag_test.cc).
#pragma once
#include "transform.h"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <utility>
#include <vector>

namespace mag {

using Limb = uint64_t;
using Wide = unsigned __int128;

// The limbs of a number, the lowest first, no zero at the end. Used like a std::vector, but up to Own limbs need no
// malloc, which would take longer than the arithmetic on them
class Mag {
  static const size_t Own = 10;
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
  void drop() {
    if (p != own) {
      delete[] p;
    }
  }
  void take(Mag &b) { // this has nothing
    if (b.p == b.own) {
      std::copy(b.p, b.p + b.n, own);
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
  Mag(const Mag &b) { append(b.begin(), b.end()); }
  Mag(Mag &&b) noexcept { take(b); }
  ~Mag() { drop(); }
  Mag &operator=(const Mag &b) {
    if (this != &b) {
      n = 0;
      append(b.begin(), b.end());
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
      std::fill(p + n, p + size, 0);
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

// From so many limbs on the methods for long numbers are faster (measured)
const size_t KaratsubaFrom = 32, ToomFrom = 50, DivideFrom = 48, TransformFrom = 400;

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
inline Limb addN(Limb *r, const Limb *a, const Limb *b, size_t n) { // the carry
  Limb c = 0;
  for (size_t i = 0; i < n; ++i) {
    Wide s = (Wide)a[i] + b[i] + c;
    r[i] = (Limb)s;
    c = (Limb)(s >> 64);
  }
  return c;
}
inline Limb subN(Limb *r, const Limb *a, const Limb *b, size_t n) { // the borrow
  Limb c = 0;
  for (size_t i = 0; i < n; ++i) {
    Wide s = (Wide)a[i] - b[i] - c;
    r[i] = (Limb)s;
    c = (Limb)(s >> 64) & 1;
  }
  return c;
}
inline void carryInto(Limb *r, Limb c) { // r has room
  for (; c; ++r) {
    *r += c;
    c = *r < c;
  }
}
inline Limb addMul(Limb *r, const Limb *a, size_t n, Limb x) { // r += a * x; the limb above
  Limb c = 0;
  for (size_t i = 0; i < n; ++i) {
    Wide s = (Wide)a[i] * x + r[i] + c;
    r[i] = (Limb)s;
    c = (Limb)(s >> 64);
  }
  return c;
}
inline Limb subMul(Limb *r, const Limb *a, size_t n, Limb x) { // r -= a * x; what is missing above
  Limb c = 0;
  for (size_t i = 0; i < n; ++i) {
    Wide p = (Wide)a[i] * x + c;
    Limb low = (Limb)p;
    c = (Limb)(p >> 64) + (r[i] < low);
    r[i] -= low;
  }
  return c;
}

// r = a * b, of an + bn limbs; r is neither
inline void mulSchool(Limb *r, const Limb *a, size_t an, const Limb *b, size_t bn) {
  std::fill(r, r + an, 0);
  for (size_t j = 0; j < bn; ++j) {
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
// N log N; the other one's as an bn^0.465. The factor is measured, for squares too. For an = bn it is so from about 1200 on
inline bool transformed(size_t an, size_t bn) {
  if (bn < TransformFrom) {
    return false;
  }
  double n = (double)transform::length(an, bn, transform::digitBits(bn));
  return n * log2(n) * 0.395 < (double)an * pow((double)bn, 0.465);
}

inline size_t roomFor(size_t n) { return 6 * n + 400; }

inline void mulN(Limb *r, const Limb *a, const Limb *b, size_t n, Limb *t);
inline void mulAny(Limb *r, const Limb *a, size_t an, const Limb *b, size_t bn, Limb *t);

// The polynomial x0 + x1 X + x2 X^2, of parts with k, k and h <= k limbs, at 1, at -1 without its sign, and at 2: k limbs
// each at p, p + k and p + 2k, and the limbs above them in top. Is the value at -1 below 0?
inline bool toomValues(Limb *p, Limb *top, const Limb *x, size_t k, size_t h) {
  const Limb *x1 = x + k, *x2 = x + 2 * k;
  Limb *m = p + k, *d = p + 2 * k;
  Limb cs = 0, cp = 0, cm = 0, cd = 0;
  auto at = [&](size_t i, Limb z) {
    Limb u = x[i], y = x1[i];
    Wide s = (Wide)u + z + cs, plus = (Wide)(Limb)s + y + cp, minus = (Wide)(Limb)s - y - cm, two = ((Wide)z << 2) + ((Wide)y << 1) + u + cd;
    cs = (Limb)(s >> 64);
    p[i] = (Limb)plus;
    cp = (Limb)(plus >> 64);
    m[i] = (Limb)minus;
    cm = (Limb)(minus >> 64) & 1;
    d[i] = (Limb)two;
    cd = (Limb)(two >> 64);
  };
  for (size_t i = 0; i < h; ++i) {
    at(i, x2[i]);
  }
  for (size_t i = h; i < k; ++i) {
    at(i, 0);
  }
  top[0] = cs + cp;
  top[1] = cs - cm;
  top[2] = cd;
  if (cs >= cm) {
    return false;
  }
  Limb c = 1;
  for (size_t i = 0; i < k; ++i) {
    m[i] = ~m[i] + c;
    c = c && !m[i];
  }
  top[1] = 0;
  return true;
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
  const Limb *v1 = v, *vm = v + w, *v2 = v + 2 * w, *c0 = r, *c4 = r + 4 * k;
  Limb *c1 = v, *c3 = v + w, *c2 = r + 2 * k;
  Limb turn = minus ? 0 : ~(Limb)0; // x - v-1 is x + (vm ^ turn) + (turn & 1)
  Limb ca = turn & 1, ce = ca, bf = 0, bg = 0, bh = 0, b1 = 0, b2 = 0, third = 0, e0 = 0, g0 = 0, f0 = 0, z0 = 0;
  auto at = [&](size_t i, Limb x0, Limb z) {
    Limb m = vm[i] ^ turn;
    Wide x = (Wide)v2[i] + m + ca;
    ca = (Limb)(x >> 64);
    Wide y = (Wide)(Limb)x * 0x5555555555555555; // a third: the inverse of 3 is -(B^w - 1) / 3
    Limb low = (Limb)y, under = third < low;
    Limb d = third - low;
    third = d - (Limb)(y >> 64) - under;
    Wide e = (Wide)v1[i] + m + ce;
    ce = (Limb)(e >> 64);
    Wide f = (Wide)v1[i] - x0 - bf;
    bf = (Limb)(f >> 64) & 1;
    Wide g = (Wide)d - (Limb)f - bg;
    bg = (Limb)(g >> 64) & 1;
    Wide g2 = (Wide)(Limb)g - (z << 2 | z0 >> 62) - bh;
    bh = (Limb)(g2 >> 64) & 1;
    if (i) {
      Limb odd = e0 >> 1 | (Limb)e << 63, x3 = g0 >> 1 | (Limb)g2 << 63;
      Wide x1 = (Wide)odd - x3 - b1;
      b1 = (Limb)(x1 >> 64) & 1;
      Wide x2 = (Wide)f0 - odd - z0 - b2;
      b2 = (Limb)0 - (Limb)(x2 >> 64);
      c1[i - 1] = (Limb)x1;
      c2[i - 1] = (Limb)x2;
      c3[i - 1] = x3;
    }
    e0 = (Limb)e;
    f0 = (Limb)f;
    g0 = (Limb)g2;
    z0 = z;
  };
  for (size_t i = 0; i < ha + hb; ++i) {
    at(i, c0[i], c4[i]);
  }
  for (size_t i = ha + hb; i < 2 * k; ++i) {
    at(i, c0[i], 0);
  }
  at(2 * k, 0, 0);
  Limb odd = e0 >> 1, x3 = g0 >> 1;
  c1[2 * k] = odd - x3 - b1;
  c3[2 * k] = x3;
  Limb top = f0 - odd - z0 - b2;
  carryInto(r + 4 * k, top); // c2 has w limbs too
  carryInto(r + k + w, addN(r + k, r + k, c1, w));
  size_t l = std::min(w, k + ha + hb);
  Limb c = addN(r + 3 * k, r + 3 * k, c3, l);
  if (3 * k + l < an + bn) {
    carryInto(r + 3 * k + w, c);
  }
}

// r = a * b, both of n limbs; r is neither. t has roomFor(n). Karatsuba: with a = a1 B + a0 and b = b1 B + b0,
// the middle a1 b0 + a0 b1 is a1 b1 + a0 b0 - (a0 - a1) (b0 - b1). If a and b are the same place, all are squares
inline void mulN(Limb *r, const Limb *a, const Limb *b, size_t n, Limb *t) {
  if (n < KaratsubaFrom) {
    if (a == b) {
      squareSchool(r, a, n);
    } else {
      mulSchool(r, a, n, b, n);
    }
    return;
  }
  if (transformed(n, n)) {
    transform::product(r, a, n, b, n);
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
    transform::product(r, a, an, b, bn);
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

inline Limb divSmall(Mag &a, Limb d) { // a /= d; the remainder
  int s = __builtin_clzll(d);
  Limb r = 0, v = inverseOf(d << s);
  if (s) {
    r = a.empty() ? 0 : a.back() >> (64 - s);
  }
  for (size_t i = a.size(); i--;) {
    Limb x = s ? a[i] << s | (i ? a[i - 1] >> (64 - s) : 0) : a[i];
    a[i] = divLimb(r, x, d << s, v, r);
  }
  trim(a);
  return r >> s;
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
  if (n < DivideFrom || m < DivideFrom) {
    Mag v = shiftLeft(b, s);
    r = shiftLeft(a, s);
    r.resize(a.size() + 1);
    q.clear();
    q.resize(m);
    divSchool(q.data(), r.data(), v.data(), n, m);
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
