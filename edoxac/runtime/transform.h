// The product of two long natural numbers by a number theoretic transform, for mag.h. For ARM64 there is a faster one in
// transform_fp.h, except for numbers of more than 33 million bits.
//
// The numbers are taken as polynomials whose coefficients are their digits to the base 2^k. The product of these
// polynomials is computed modulo x^N - 1, where N is at least its length, and modulo p = 2^64 - 2^32 + 1, which is larger
// than every coefficient of it: at the N roots of x^N - 1 it is a product of numbers. (J. M. Pollard, The fast Fourier
// transform in a finite field, 1971.) p - 1 = 2^32 (2^32 - 1), and 7 has this order, so that there are roots for N = 2^m
// and for N = 3 * 2^m, up to 2^32.
//
// Words from p to 2^64 - 1 stand for numbers below p too. "Small" is a word below p.
#pragma once
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>

namespace transform {

using Word = uint64_t;
using Wide = unsigned __int128;

const Word P = 0xffffffff00000001, E = 0xffffffff; // 2^64 = E modulo p

inline Word small(Word x) { return x >= P ? x - P : x; }
// a and b any words, one of them small: the sum or difference, any word. With a carry it is below p, so that adding E does
// not carry again; for a borrow it is alike
inline Word add(Word a, Word b) {
  Word s = a + b;
  return s < a ? s + E : s;
}
inline Word sub(Word a, Word b) { // b small
  Word d = a - b;
  return a < b ? d - E : d;
}
// h 2^64 + l with h = h1 2^32 + h0, small: 2^96 = -1, so it is l - h1 + h0 E
inline Word reduceAny(Word h, Word l) { // any word
  Word h1 = h >> 32, t = l - h1, u = (h & E) * E;
  t = l < h1 ? t - E : t;
  return add(t, u);
}
inline Word reduce(Word h, Word l) { return small(reduceAny(h, l)); }
inline Word mulAny(Word a, Word b) {
  Wide x = (Wide)a * b;
  return reduceAny((Word)(x >> 64), (Word)x);
}
inline Word mul(Word a, Word b) { return small(mulAny(a, b)); }
inline Word timesI(Word a) { return reduce(a >> 16, a << 48); } // 2^48, whose square is -1
inline Word power(Word b, Word e) {
  Word r = 1;
  for (; e; e >>= 1, b = mul(b, b)) {
    if (e & 1) {
      r = mul(r, b);
    }
  }
  return r;
}

// roots[k] is the power f(k) of a root of unity, where f(k) = 1/4, 1/8, 3/8, 1/16, ... of a turn: the bits of k in reverse
// order, after a 0. So roots[2k]^2 = roots[k] and roots[2k + 1] = i roots[2k]. n is a power of 2
inline void makeRoots(Word *roots, size_t n) {
  roots[0] = 1;
  Word turn = 1u << 30; // 1/4 of a turn is the power (p - 1) / 4 = E 2^30
  for (size_t h = 1; h < n; h *= 2, turn /= 2) {
    Word w = power(power(7, E), turn);
    for (size_t i = 0; i < h; ++i) {
      roots[h + i] = mul(roots[i], w);
    }
  }
}
// 1 / roots[k]: half a turn, which is -1, less the angle of another root, that of k with all bits after the first one changed
inline Word inverseRoot(const Word *roots, size_t k) {
  if (!k) {
    return 1;
  }
  size_t h = (size_t)1 << (63 - __builtin_clzll(k));
  return P - roots[3 * h - 1 - k];
}

// a, of n = 2^m words, is a polynomial modulo x^n - roots[k]^2: its values at the roots of that, in the order of roots. Two
// steps at once: first modulo x^(n/2) -+ roots[k], then modulo x^(n/4) -+ z and x^(n/4) -+ i z, with z = roots[2k]
inline void forward(Word *a, size_t n, size_t k, const Word *roots) {
  if (n == 2) {
    Word u = a[0], v = mul(a[1], roots[k]);
    a[0] = add(u, v);
    a[1] = sub(u, v);
  }
  if (n <= 2) {
    return;
  }
  size_t h = n / 4;
  Word y = roots[k], z = roots[2 * k], yz = mul(y, z);
  for (Word *q = a; q < a + h; ++q) {
    Word u = q[0], b = mulAny(q[h], z), c = mul(q[2 * h], y), d = mul(q[3 * h], yz);
    Word e = add(u, c), f = sub(u, c), g = small(add(b, d)), i = timesI(sub(b, d));
    q[0] = add(e, g);
    q[h] = sub(e, g);
    q[2 * h] = add(f, i);
    q[3 * h] = sub(f, i);
  }
  if (h > 1) {
    for (size_t j = 0; j < 4; ++j) {
      forward(a + j * h, h, 4 * k + j, roots);
    }
  }
}
// The way back, without the factor 1 / n
inline void backward(Word *a, size_t n, size_t k, const Word *roots) {
  if (n == 2) {
    Word u = a[0], v = small(a[1]);
    a[0] = add(u, v);
    a[1] = mul(sub(u, v), inverseRoot(roots, k));
  }
  if (n <= 2) {
    return;
  }
  size_t h = n / 4;
  if (h > 1) {
    for (size_t j = 0; j < 4; ++j) {
      backward(a + j * h, h, 4 * k + j, roots);
    }
  }
  Word y = inverseRoot(roots, k), z = inverseRoot(roots, 2 * k), yz = mul(y, z);
  for (Word *q = a; q < a + h; ++q) {
    Word s = q[0], t = small(q[h]), u = q[2 * h], v = small(q[3 * h]);
    Word e = add(s, t), g = sub(s, t), f = small(add(u, v)), i = timesI(sub(u, v)); // times i instead of by i: the sign is below
    q[0] = add(e, f);
    q[h] = mul(sub(g, i), z);
    q[2 * h] = mul(sub(e, f), y);
    q[3 * h] = mul(add(g, i), yz);
  }
}

// The transform of n = third or n = 3 third words; third is a power of 2. For the latter, x^n - 1 is the product of
// x^third - c for the three cubic roots c of 1, and x is replaced by turns[1] x or turns[1]^2 x, which makes c to 1
struct Plan {
  size_t n, third;
  std::unique_ptr<Word[]> roots, turns; // turns[i]: the powers of a root of the order n, below third

  Plan(size_t n, size_t third) : n(n), third(third), roots(new Word[std::max<size_t>(third / 2, 1)]) {
    makeRoots(roots.get(), std::max<size_t>(third / 2, 1));
    if (n != third) {
      turns.reset(new Word[third]);
      Word w = power(7, (P - 1) / n);
      turns[0] = 1;
      for (size_t h = 1; h < third; h *= 2, w = mul(w, w)) { // w: the power h
        for (size_t i = 0; i < h; ++i) {
          turns[h + i] = mul(turns[i], w);
        }
      }
    }
  }
  static Word cubic() { return power(7, (P - 1) / 3); }
  void forward(Word *a) const {
    if (n != third) {
      const Word c = cubic(); // u + c v + c^2 t = u - t + c (v - t), as 1 + c + c^2 = 0
      for (size_t i = 0; i < third; ++i) {
        Word *q = a + i, w = turns[i];
        Word u = q[0], v = small(q[third]), t = small(q[2 * third]), m = mul(sub(v, t), c);
        q[0] = add(add(u, v), t);
        q[third] = mulAny(add(sub(u, t), m), w);
        q[2 * third] = mulAny(sub(sub(u, v), m), mul(w, w));
      }
    }
    for (size_t at = 0; at < n; at += third) {
      transform::forward(a + at, third, 0, roots.get());
    }
  }
  void backward(Word *a) const { // with the factor 1 / n; the results are small
    for (size_t at = 0; at < n; at += third) {
      transform::backward(a + at, third, 0, roots.get());
    }
    const Word f = P - (P - 1) / n; // n f = 1 modulo p
    if (n == third) {
      for (size_t i = 0; i < n; ++i) {
        a[i] = mul(a[i], f);
      }
      return;
    }
    // 1 / turns[i] is turns[third - i] over the root to the power third, which is c
    const Word c = cubic(), back = mul(c, c), f2 = mul(f, back), f3 = mul(f2, back);
    for (size_t i = 0; i < third; ++i) {
      Word *q = a + i, w = i ? turns[third - i] : c;
      Word u = mul(q[0], f), v = mul(q[third], mul(w, f2)), t = mul(q[2 * third], mul(mul(w, w), f3));
      Word m = mul(sub(v, t), c);
      q[0] = small(add(add(u, v), t));
      q[third] = small(sub(sub(u, v), m));
      q[2 * third] = small(add(sub(u, t), m));
    }
  }
};

inline size_t digits(size_t limbs, unsigned k) { return (limbs * 64 + k - 1) / k; }

// The widest digits for which all sums of products are below p: each has at most as many products as the shorter number,
// of n limbs, has digits
inline unsigned digitBits(size_t n) {
  unsigned k = 30;
  while ((Wide)digits(n, k) << (2 * k) >= P) {
    --k;
  }
  return k;
}

inline void split(Word *to, size_t n, const Word *a, size_t an, unsigned k) {
  const Word mask = ((Word)1 << k) - 1;
  size_t count = digits(an, k);
  for (size_t i = 0, bit = 0; i < count; ++i, bit += k) {
    size_t at = bit / 64, by = bit % 64;
    Word x = a[at] >> by;
    if (by + k > 64 && at + 1 < an) {
      x |= a[at + 1] << (64 - by);
    }
    to[i] = x & mask;
  }
  std::fill(to + count, to + n, 0);
}
inline void join(Word *r, size_t rn, const Word *a, size_t n, unsigned k) {
  const Word mask = ((Word)1 << k) - 1;
  Wide carry = 0;
  std::fill(r, r + rn, 0);
  for (size_t i = 0, bit = 0; bit < rn * 64; ++i, bit += k) {
    carry += i < n ? a[i] : 0;
    Word x = (Word)carry & mask;
    carry >>= k;
    size_t at = bit / 64, by = bit % 64;
    r[at] |= x << by;
    if (by + k > 64 && at + 1 < rn) {
      r[at + 1] |= x >> (64 - by);
    }
  }
}

// How many words the transform for numbers of an and bn limbs has, in digits of k bits
inline size_t length(size_t an, size_t bn, unsigned k) {
  size_t need = digits(an, k) + digits(bn, k), n = 4;
  while (n < need) {
    n *= 2;
  }
  return n / 4 * 3 >= need ? n / 4 * 3 : n;
}

// r = a * b, of an + bn limbs, an and bn > 0; r may be a or b. If these are the same, there is one transform less
inline void product(Word *r, const Word *a, size_t an, const Word *b, size_t bn) {
  unsigned k = digitBits(std::min(an, bn));
  size_t n = length(an, bn, k);
  Plan plan(n, n % 3 ? n : n / 3);
  std::unique_ptr<Word[]> x(new Word[plan.n]), y;
  split(x.get(), plan.n, a, an, k);
  plan.forward(x.get());
  const Word *z = x.get();
  if (a != b || an != bn) {
    y.reset(new Word[plan.n]);
    split(y.get(), plan.n, b, bn, k);
    plan.forward(y.get());
    z = y.get();
  }
  for (size_t i = 0; i < plan.n; ++i) {
    x[i] = mul(x[i], z[i]);
  }
  plan.backward(x.get());
  join(r, an + bn, x.get(), plan.n, k);
}

// Products modulo B^limbs - 1, with B = 2^64, for numbers whose transforms are kept. The number of digits is divisible by 64, so
// that they end with a limb
struct Cyclic {
  unsigned k;
  Plan plan;
  size_t limbs;
  static const size_t Room = 2; // so many limbs more than `limbs` are written
  using Image = std::unique_ptr<Word[]>;

  static size_t length(size_t limbs, unsigned k) {
    size_t n = 256;
    while (n * k < limbs * 64) {
      n *= 2;
    }
    return n / 4 * 3 * k >= limbs * 64 ? n / 4 * 3 : n;
  }
  static size_t third(size_t n) { return n % 3 ? n : n / 3; }
  Cyclic(size_t atLeast, size_t shorter) // so many limbs; and the length of the shorter number of each product
      : k(digitBits(shorter)), plan(length(atLeast, k), third(length(atLeast, k))), limbs(plan.n / 64 * k) {}
  Image image(const Word *a, size_t an) const { // an <= limbs
    Image x(new Word[plan.n]);
    split(x.get(), plan.n, a, an, k);
    plan.forward(x.get());
    return x;
  }
  void product(Word *r, Image &a, const Image &b) const { // a is used up
    for (size_t i = 0; i < plan.n; ++i) {
      a[i] = mul(a[i], b[i]);
    }
    plan.backward(a.get());
    join(r, limbs + Room, a.get(), plan.n, k);
    Word c = 0;
    for (size_t i = 0; i < Room; ++i) { // what is above is worth the same below
      Wide s = (Wide)r[i] + r[limbs + i] + c;
      r[i] = (Word)s;
      c = (Word)(s >> 64);
    }
    for (size_t i = Room; c; ++i) { // a carry at the end begins again below
      i = i == limbs ? 0 : i;
      c = !++r[i];
    }
  }
};

} // namespace transform
