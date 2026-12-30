// The product of two long natural numbers by three number theoretic transforms with floating point numbers, for mag.h. For
// ARM64, whose vector units do several times as many products of doubles as the others do of whole numbers; transform.h has
// the transform for all processors. (The idea is that of fft_small in FLINT.)
//
// The numbers are polynomials whose coefficients are their limbs. Their product is computed modulo x^N - 1 and modulo three
// primes just below 2^50, and each coefficient of it, which is below 2^64 2^64 times the number of limbs, from its three
// remainders. The primes are 1 modulo 15 * 2^24, so there are roots for N = 2^m and for N = 3 * 2^m.
//
// All doubles here are whole numbers, and all remainders are exact, as long as no number reaches 2^53. The bounds, in units
// of the prime p < 2^50:
//   reduce a    a - q p, where q is a / p rounded: at most 1/2, and a little more
//   times a b   with b at most 1/2 (all roots are): a b is h + l, where h is the rounded product and l its error, which
//               fused multiply-add gives exactly. q is h / p rounded. It is wrong by at most 1/2 and by three roundings of
//               2^-53 of a b / p <= 2^50 |a| / 2 more, which makes 1/2 + 3/16 |a|. h - q p is a whole number below 2^53 too,
//               so it is exact, and so is the result a b - q p, at most 1/2 + 3/16 |a|
//   forward     the numbers going into a step are at most 4.6. Then those after `times` are at most 1.4, their sums and
//               differences 2.8, and what goes out, one reduced number and three of these, is at most 1/2 + 3 * 1.4 < 4.7,
//               or more exactly the solution M < 4.6 of M = 1/2 + 3 (1/2 + 3/16 M). The first step has only one
//               product: its numbers are at most 0.9, so four of them are at most 3.6
//   backward    the numbers going into a step are below 2. Then sums of four of them are below 8, that is 2^53, and
//               1/2 + 3/16 * 8 = 2
// These bounds, and `join`, are proved in proofs/EdoxaProofs/Doubles.lean.
#pragma once
#if defined(__aarch64__) && !defined(EDOXA_PLAIN_LIMBS)
#define EDOXA_FP_TRANSFORM
#include <algorithm>
#include <arm_neon.h>
#include <cstddef>
#include <cstdint>
#include <memory>

namespace transform_fp {

using Word = uint64_t;
using Wide = unsigned __int128;
using V = float64x2_t;

inline V load(const double *a) { return vld1q_f64(a); }
inline void store(double *a, V x) { vst1q_f64(a, x); }

inline Word times(Word a, Word b, Word p) { return (Word)((Wide)a * b % p); }
inline Word power(Word b, Word e, Word p) {
  Word r = 1;
  for (; e; e >>= 1, b = times(b, b, p)) {
    if (e & 1) {
      r = times(r, b, p);
    }
  }
  return r;
}

const unsigned Levels = 24;
const Word Order = (Word)3 << Levels;
const size_t Ready = 2048; // so many roots are kept

// Numbers modulo p
struct Field {
  Word p;
  V vp, inverse;    // of p
  Word whole[Levels + 1]; // whole[j]: a root of 1 of the order 3 * 2^j; that to the power 3 has the order 2^j
  V i;              // a root of the order 4
  std::unique_ptr<double[]> ready;

  Field(Word p, Word root) : p(p), vp(vdupq_n_f64((double)p)), inverse(vdupq_n_f64(1.0 / (double)p)), ready(new double[Ready]) {
    whole[Levels] = root;
    for (unsigned j = Levels; j--;) {
      whole[j] = times(whole[j + 1], whole[j + 1], p);
    }
    i = all(ofOrder(2));
    makeRoots(ready.get(), Ready);
  }
  Word ofOrder(unsigned j) const { return power(whole[j], 3, p); } // 2^j
  double nearZero(Word x) const { return x > p / 2 ? -(double)(p - x) : (double)x; } // at most 1/2
  V all(Word x) const { return vdupq_n_f64(nearZero(x)); }

  V reduce(V a) const { return vfmsq_f64(a, vrndnq_f64(vmulq_f64(a, inverse)), vp); }
  V mul(V a, V b) const {
    V h = vmulq_f64(a, b), q = vrndnq_f64(vmulq_f64(h, inverse));
    return vsubq_f64(vfmsq_f64(h, q, vp), vfmsq_f64(h, a, b)); // the latter is -l
  }
  V root(V a, V b) const { return reduce(mul(a, b)); } // a product of roots, at most 1/2 again
  // roots[k] is the power f(k) of a root of unity, where f(k) = 1/4, 1/8, 3/8, 1/16, ... of a turn, as in transform.h. n is a
  // power of 2
  void makeRoots(double *roots, size_t n) const {
    roots[0] = 1;
    roots[1] = nearZero(ofOrder(2));
    unsigned j = 3;
    for (size_t h = 2; h < n; h *= 2, ++j) {
      V w = all(ofOrder(j));
      for (size_t k = 0; k < h; k += 2) {
        store(roots + h + k, root(load(roots + k), w));
      }
    }
  }
};
inline const Field &field(int j) { // each made once, when it is needed first
  static const Field fields[3] = {{1125896819834881, power(102994548316390, 5, 1125896819834881)},
                                  {1125894051594241, power(761374569555941, 5, 1125894051594241)},
                                  {1125893296619521, power(526165120802247, 5, 1125893296619521)}};
  return fields[j];
}

// Four numbers of a step forward: modulo x^(n/2) -+ y, then modulo x^(n/4) -+ z and x^(n/4) -+ i z
inline void after(const Field &f, V &a, V &b, V &c, V &d) { // the latter three with their roots
  V e = vaddq_f64(a, c), g = vsubq_f64(a, c), s = vaddq_f64(b, d), t = f.mul(vsubq_f64(b, d), f.i);
  a = vaddq_f64(e, s);
  b = vsubq_f64(e, s);
  c = vaddq_f64(g, t);
  d = vsubq_f64(g, t);
}
inline void stepForward(const Field &f, V &a, V &b, V &c, V &d, V y, V z, V yz) {
  a = f.reduce(a);
  b = f.mul(b, z);
  c = f.mul(c, y);
  d = f.mul(d, yz);
  after(f, a, b, c, d);
}
// The way back, without the factor 1/4 and without the roots
inline void before(const Field &f, V &a, V &b, V &c, V &d) {
  V e = vaddq_f64(a, b), g = vsubq_f64(a, b), s = vaddq_f64(c, d), t = f.mul(vsubq_f64(c, d), f.i); // times i for by i: the sign is below
  a = vaddq_f64(e, s);
  b = vsubq_f64(g, t);
  c = vsubq_f64(e, s);
  d = vaddq_f64(g, t);
}
inline void stepBackward(const Field &f, V &a, V &b, V &c, V &d, V y, V z, V yz) {
  before(f, a, b, c, d);
  a = f.reduce(a);
  b = f.mul(b, z);
  c = f.mul(c, y);
  d = f.mul(d, yz);
}
// step(a, b, c, d) for the numbers at the same place in the four quarters of n numbers
template <class Step> void quarters(double *a, size_t n, Step step) {
  size_t h = n / 4;
  for (double *q = a; q < a + h; q += 2) {
    V x0 = load(q), x1 = load(q + h), x2 = load(q + 2 * h), x3 = load(q + 3 * h);
    step(x0, x1, x2, x3);
    store(q, x0);
    store(q + h, x1);
    store(q + 2 * h, x2);
    store(q + 3 * h, x3);
  }
}

// The transform of n = third or n = 3 third words; third is a power of 2, at least 16. As in transform.h, but the values in
// each group of 8 or 4 are left in the order in which vectors have them
struct Plan {
  const Field &f;
  size_t n, third;
  std::unique_ptr<double[]> made, turns; // turns: the powers of a root of the order n, below third, and their squares
  const double *roots;

  static unsigned log(size_t n) { return 63 - (unsigned)__builtin_clzll(n); }
  void powers(double *t, Word w) const {
    t[0] = 1;
    t[1] = f.nearZero(w);
    for (size_t h = 2; h < third; h *= 2) {
      w = times(w, w, f.p);
      V x = f.all(w);
      for (size_t i = 0; i < h; i += 2) {
        store(t + h + i, f.root(load(t + i), x));
      }
    }
  }
  Plan(const Field &f, size_t n, size_t third) : f(f), n(n), third(third), roots(f.ready.get()) {
    if (third / 2 > Ready) {
      made.reset(new double[third / 2]);
      f.makeRoots(made.get(), third / 2);
      roots = made.get();
    }
    if (n != third) {
      turns.reset(new double[2 * third]);
      Word w = f.whole[log(third)];
      powers(turns.get(), w);
      powers(turns.get() + third, times(w, w, f.p));
    }
  }
  double inverseRoot(size_t k) const {
    if (!k) {
      return 1;
    }
    size_t h = (size_t)1 << log(k);
    return -roots[3 * h - 1 - k];
  }

  // a, of n words, is a polynomial modulo x^n - roots[k]^2. `first`: k is 0 and the numbers are at most 0.9
  void forward(double *a, size_t n, size_t k, bool first) const {
    const Field &f = this->f;
    size_t h = n / 4;
    if (first) {
      quarters(a, n, [&f](V &a, V &b, V &c, V &d) { after(f, a, b, c, d); });
    } else {
      V y = vdupq_n_f64(roots[k]), z = vdupq_n_f64(roots[2 * k]), yz = f.root(y, z);
      quarters(a, n, [&f, y, z, yz](V &a, V &b, V &c, V &d) { stepForward(f, a, b, c, d, y, z, yz); });
    }
    k *= 4;
    if (h > 4) {
      for (size_t j = 0; j < 4; ++j) {
        forward(a + j * h, h, k + j, false);
      }
      return;
    }
    for (size_t j = 0; j < 4; j += 2) { // two groups at once
      V y = load(roots + k + j);
      if (h == 4) {
        double *q = a + 4 * j;
        V z = vuzp1q_f64(load(roots + 2 * (k + j)), load(roots + 2 * (k + j) + 2));
        V p0 = load(q), p1 = load(q + 2), p2 = load(q + 4), p3 = load(q + 6);
        V x0 = vuzp1q_f64(p0, p2), x1 = vuzp2q_f64(p0, p2), x2 = vuzp1q_f64(p1, p3), x3 = vuzp2q_f64(p1, p3);
        stepForward(f, x0, x1, x2, x3, y, z, f.root(y, z));
        store(q, x0);
        store(q + 2, x1);
        store(q + 4, x2);
        store(q + 6, x3);
      } else {
        double *q = a + 2 * j;
        V p0 = load(q), p1 = load(q + 2), u = f.reduce(vuzp1q_f64(p0, p1)), v = f.mul(vuzp2q_f64(p0, p1), y);
        store(q, vaddq_f64(u, v));
        store(q + 2, vsubq_f64(u, v));
      }
    }
  }
  // The way back without the factor 1 / n. `last`: the numbers are not reduced after it, so they are below 8
  void backward(double *a, size_t n, size_t k, bool last) const {
    const Field &f = this->f;
    size_t h = n / 4, m = 4 * k;
    for (size_t j = 0; j < 4; ++j) {
      if (h > 4) {
        backward(a + j * h, h, m + j, false);
        continue;
      }
      if (j % 2) {
        continue;
      }
      V y = {inverseRoot(m + j), inverseRoot(m + j + 1)};
      if (h == 4) {
        double *q = a + 4 * j;
        V z = {inverseRoot(2 * (m + j)), inverseRoot(2 * (m + j) + 2)};
        V x0 = load(q), x1 = load(q + 2), x2 = load(q + 4), x3 = load(q + 6);
        stepBackward(f, x0, x1, x2, x3, y, z, f.root(y, z));
        store(q, vzip1q_f64(x0, x1));
        store(q + 2, vzip1q_f64(x2, x3));
        store(q + 4, vzip2q_f64(x0, x1));
        store(q + 6, vzip2q_f64(x2, x3));
      } else {
        double *q = a + 2 * j;
        V u = load(q), v = load(q + 2), s = f.reduce(vaddq_f64(u, v)), t = f.mul(vsubq_f64(u, v), y);
        store(q, vzip1q_f64(s, t));
        store(q + 2, vzip2q_f64(s, t));
      }
    }
    if (last) {
      quarters(a, n, [&f](V &a, V &b, V &c, V &d) { before(f, a, b, c, d); });
    } else {
      V y = vdupq_n_f64(inverseRoot(k)), z = vdupq_n_f64(inverseRoot(2 * k)), yz = f.root(y, z);
      quarters(a, n, [&f, y, z, yz](V &a, V &b, V &c, V &d) { stepBackward(f, a, b, c, d, y, z, yz); });
    }
  }

  void forward(double *a) const { // numbers little more than 1/2; the values are at most 4.6
    if (n != third) {
      const Field &f = this->f;
      const V c = f.all(f.whole[0]);
      const double *w = turns.get(), *ww = w + third;
      for (size_t i = 0; i < third; i += 2) { // see transform.h
        double *q = a + i;
        V u = load(q), v = load(q + third), t = load(q + 2 * third), m = f.mul(vsubq_f64(v, t), c);
        store(q, vaddq_f64(vaddq_f64(u, v), t)); // at most 1.6; the others at most 0.9: so sums of four are below 4.7
        store(q + third, f.mul(vaddq_f64(vsubq_f64(u, t), m), load(w + i)));
        store(q + 2 * third, f.mul(vsubq_f64(vsubq_f64(u, v), m), load(ww + i)));
      }
    }
    for (size_t at = 0; at < n; at += third) {
      forward(a + at, third, 0, n == third || at);
    }
  }
  void backward(double *a) const { // numbers below 2, before and after; with the factor 1 / n
    const Field &f = this->f;
    for (size_t at = 0; at < n; at += third) {
      backward(a + at, third, 0, true);
    }
    const Word g = f.p - (f.p - 1) / n, c = f.whole[0], cc = times(c, c, f.p); // n g = 1 modulo p
    const V s = f.all(g);
    if (n == third) {
      for (size_t i = 0; i < n; i += 2) {
        store(a + i, f.mul(load(a + i), s));
      }
      return;
    }
    // 1 / w^i is w^(third - i) / c, and 1 / c is c^2
    const V vc = f.all(c), s1 = f.all(times(g, cc, f.p)), s2 = f.all(times(g, c, f.p));
    const double *w = turns.get(), *ww = w + third;
    for (size_t i = 0; i < third; i += 2) {
      double *q = a + i;
      size_t j = third - i;
      V x = {i ? w[j] : f.nearZero(c), w[j - 1]}, xx = {i ? ww[j] : f.nearZero(cc), ww[j - 1]};
      V u = f.mul(load(q), s), v = f.mul(f.mul(load(q + third), x), s1), t = f.mul(f.mul(load(q + 2 * third), xx), s2);
      u = f.reduce(u); // v and t are below 0.9
      V m = f.mul(vsubq_f64(v, t), vc);
      store(q, f.reduce(vaddq_f64(vaddq_f64(u, v), t)));
      store(q + third, f.reduce(vsubq_f64(vsubq_f64(u, v), m)));
      store(q + 2 * third, f.reduce(vaddq_f64(vsubq_f64(u, t), m)));
    }
  }
  void split(double *to, const Word *a, size_t an) const { // the limbs modulo p, at most 1/2 and 2^32
    const uint64x2_t low = vdupq_n_u64(0xffffffff);
    const V up = vdupq_n_f64(4294967296.0);
    for (size_t i = 0; i < an; i += 2) {
      uint64x2_t x = {a[i], i + 1 < an ? a[i + 1] : 0};
      V h = vmulq_f64(vcvtq_f64_u64(vshrq_n_u64(x, 32)), up); // 32 bits and zeros, so exact, and what is left of it as well
      store(to + i, vaddq_f64(f.reduce(h), vcvtq_f64_u64(vandq_u64(x, low))));
    }
    std::fill(to + an + an % 2, to + n, 0.0);
  }
};

const size_t Most = (size_t)1 << 19; // limbs of the shorter number, so that a coefficient is below a seventh of p0 p1 p2

inline size_t length(size_t an, size_t bn) {
  size_t need = std::max<size_t>(an + bn - 1, 16), n = 16;
  while (n < need) {
    n *= 2;
  }
  return n / 4 * 3 >= need && n >= 64 ? n / 4 * 3 : n;
}
inline bool fits(size_t an, size_t bn) { return std::min(an, bn) <= Most && length(an, bn) <= (size_t)1 << Levels; }

// The limbs of the product from its coefficients modulo the three primes
inline void join(Word *r, size_t rn, const double *x, size_t n) {
  const Field &f1 = field(1), &f2 = field(2);
  const Word p0 = field(0).p, p1 = f1.p, p2 = f2.p;
  const Wide pp = (Wide)p0 * p1;
  const V by01 = f1.all(power(p0 % p1, p1 - 2, p1)), by02 = f2.all(power(p0 % p2, p2 - 2, p2)), by12 = f2.all(power(p1 % p2, p2 - 2, p2));
  Word c0 = 0, c1 = 0; // the carry
  for (size_t i = 0; i < rn; i += 2) {
    int64_t t0[2] = {0, 0}, t1[2] = {0, 0}, t2[2] = {0, 0};
    if (i < n) { // the coefficient is u + p0 v + p0 p1 w. v is at most 1/2, so that w is not negative; it is far below 1/2
      V u = load(x + i), v = f1.root(vsubq_f64(load(x + n + i), u), by01);
      V w = f2.root(vsubq_f64(f2.mul(vsubq_f64(load(x + 2 * n + i), u), by02), v), by12);
      vst1q_s64(t0, vcvtq_s64_f64(u));
      vst1q_s64(t1, vcvtq_s64_f64(v));
      vst1q_s64(t2, vcvtq_s64_f64(w));
    }
    for (size_t j = 0; j < 2 && i + j < rn; ++j) {
      __int128 s = (__int128)t1[j] * (int64_t)p0 + t0[j];
      Word sign = (Word)((int64_t)(s >> 64) >> 63), k = (Word)t2[j]; // s has three limbs: the lower two and its sign
      Wide m = (Wide)k * (Word)pp, h = (Wide)k * (Word)(pp >> 64);
      Wide a = (Wide)(Word)m + (Word)s + c0;
      Wide b = (Wide)(Word)(m >> 64) + (Word)h + (Word)((Wide)s >> 64) + c1 + (Word)(a >> 64);
      r[i + j] = (Word)a;
      c0 = (Word)b;
      c1 = (Word)(h >> 64) + sign + (Word)(b >> 64);
    }
  }
}

// r = a * b, of an + bn limbs, an and bn > 0; r may be a or b. If these are the same, there is one transform less
inline void product(Word *r, const Word *a, size_t an, const Word *b, size_t bn) {
  size_t n = length(an, bn), third = n % 3 ? n : n / 3;
  bool square = a == b && an == bn;
  std::unique_ptr<double[]> x(new double[(square ? 3 : 4) * n]);
  double *y = x.get() + 3 * n;
  for (int j = 0; j < 3; ++j) {
    double *z = x.get() + (size_t)j * n;
    const Plan plan(field(j), n, third);
    const Field &f = plan.f;
    plan.split(z, a, an);
    plan.forward(z);
    if (!square) {
      plan.split(y, b, bn);
      plan.forward(y);
    }
    const double *o = square ? z : y;
    for (size_t i = 0; i < n; i += 2) {
      store(z + i, f.mul(load(z + i), f.reduce(load(o + i))));
    }
    plan.backward(z);
  }
  join(r, an + bn, x.get(), n);
}

// Products modulo B^limbs - 1, with B = 2^64, for numbers whose transforms are kept
struct Cyclic {
  size_t limbs; // so many words has the transform
  Plan plans[3];
  static const size_t Room = 4; // so many limbs more than `limbs` are written
  using Image = std::unique_ptr<double[]>;

  static bool fits(size_t limbs, size_t shorter) { return shorter <= Most && transform_fp::length(limbs, 1) <= (size_t)1 << Levels; }
  static size_t third(size_t n) { return n % 3 ? n : n / 3; }
  Cyclic(size_t atLeast, size_t) // so many limbs; and the length of the shorter number of each product
      : limbs(transform_fp::length(atLeast, 1)),
        plans{{field(0), limbs, third(limbs)}, {field(1), limbs, third(limbs)}, {field(2), limbs, third(limbs)}} {}
  Image image(const Word *a, size_t an) const { // an <= limbs
    Image x(new double[3 * limbs]);
    for (size_t j = 0; j < 3; ++j) {
      plans[j].split(x.get() + j * limbs, a, an);
      plans[j].forward(x.get() + j * limbs);
    }
    return x;
  }
  void product(Word *r, Image &a, const Image &b) const { // a is used up
    for (size_t j = 0; j < 3; ++j) {
      const Field &f = plans[j].f;
      double *x = a.get() + j * limbs;
      const double *y = b.get() + j * limbs;
      for (size_t i = 0; i < limbs; i += 2) {
        store(x + i, f.mul(load(x + i), f.reduce(load(y + i))));
      }
      plans[j].backward(x);
    }
    join(r, limbs + Room, a.get(), limbs);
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

} // namespace transform_fp
#endif
