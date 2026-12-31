#pragma once
// A prototype: exp for 113 to 244 bits with 256 bits behind the point, as runtime/quick.h does with 128
#include "tables256.h"
#include <algorithm>
namespace quick256 {
using Wide = unsigned __int128;
struct Quad { uint64_t v[4]; }; // the lowest limb first
constexpr int64_t MostBits = 244;

inline Quad plus(const Quad &a, const Quad &b) {
  Quad z; Wide c = 0;
  for (int i = 0; i < 4; ++i) { c += (Wide)a.v[i] + b.v[i]; z.v[i] = (uint64_t)c; c >>= 64; }
  return z;
}
inline bool minus(const Quad &a, const Quad &b, Quad &z) { // the borrow
  uint64_t c = 0;
  for (int i = 0; i < 4; ++i) { const Wide d = (Wide)a.v[i] - b.v[i] - c; z.v[i] = (uint64_t)d; c = (uint64_t)(d >> 64) & 1; }
  return c;
}
inline Wide high(Wide a, Wide b) {
  const uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64), b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
  return (Wide)a1 * b1 + ((Wide)a1 * b0 >> 64) + ((Wide)a0 * b1 >> 64);
}
// a * b / 2^256, too small by less than 5: only the products a_i b_j with i + j >= 3, and of i + j = 3 the upper halves
inline Quad high(const Quad &a, const Quad &b) {
  const auto m = [&](int i, int j) { return (Wide)a.v[i] * b.v[j]; };
  const Wide p31 = m(3, 1), p22 = m(2, 2), p13 = m(1, 3), p32 = m(3, 2), p23 = m(2, 3), p33 = m(3, 3);
  Wide c = (m(3, 0) >> 64) + (m(2, 1) >> 64) + (m(1, 2) >> 64) + (m(0, 3) >> 64);
  c += (Wide)(uint64_t)p31 + (uint64_t)p22 + (uint64_t)p13;
  Quad z; z.v[0] = (uint64_t)c; c >>= 64;
  c += (p31 >> 64) + (p22 >> 64) + (p13 >> 64) + (uint64_t)p32 + (uint64_t)p23;
  z.v[1] = (uint64_t)c; c >>= 64;
  c += (p32 >> 64) + (p23 >> 64) + (uint64_t)p33;
  z.v[2] = (uint64_t)c; z.v[3] = (uint64_t)(c >> 64) + (uint64_t)(p33 >> 64);
  return z;
}
inline Quad load(const uint64_t *p) { return {{p[0], p[1], p[2], p[3]}}; }
inline Wide top(const uint64_t *p) { return (Wide)p[3] << 64 | p[2]; }

// e^t * 2^254 for t = T / 2^256 < 23/32
constexpr uint64_t Error = 40;
inline Quad expPart(const Quad &T) {
  Quad u = T;
  const unsigned i = (unsigned)(T.v[3] >> 59), j = (unsigned)(T.v[3] >> 54) & 31, l = (unsigned)(T.v[3] >> 49) & 31;
  u.v[3] &= ((uint64_t)1 << 49) - 1;
#ifndef PLAIN // the last terms count so little that 128 bits are enough; this saves 11 of 84 ns
  const Wide w = top(u.v);
  Wide s = top(Inverse[12]);
  for (int q = 11; q >= 7; --q) s = top(Inverse[q]) + high(s, w);
  Quad a = {{0, 0, (uint64_t)s, (uint64_t)(s >> 64)}};
  for (int q = 6; q >= 0; --q) a = plus(load(Inverse[q]), high(a, u));
#else
  Quad a = load(Inverse[12]);
  for (int q = 11; q >= 0; --q) a = plus(load(Inverse[q]), high(a, u));
#endif
  const Quad g = plus(u, high(high(u, u), a));
  Quad e = high(load(E32[i]), load(E1024[j])); // * 2^254
  e = high(e, load(E32768[l]));                // * 2^253
  e = plus(e, high(e, g));
  return plus(e, e);
}
// z = e^x * 2^254 / 2^k for x = m * 2^e, m with n limbs, n <= 4. False if x is not for this
inline bool exp(const uint64_t *m, int n, int64_t e, bool neg, Quad &z, int64_t &k) {
  while (n && !m[n - 1]) --n;
  if (!n || n > 4) return false;
  const int64_t len = 64 * n - __builtin_clzll(m[n - 1]);
  if (len + e > 20) return false;
  // |x| = N + F / 2^256, cut off: the limbs of m * 2^(e + 256)
  uint64_t f[5] = {};
  const int64_t s = e + 256, limb = s >= 0 ? s / 64 : -((-s + 63) / 64); const int bit = (int)(s - 64 * limb);
  for (int i = 0; i < n; ++i) {
    const int64_t at = i + limb;
    if (at >= 0 && at < 5) f[at] |= m[i] << bit;
    if (bit && at + 1 >= 0 && at + 1 < 5) f[at + 1] |= m[i] >> (64 - bit);
  }
  const Quad F = load(f);
  const uint64_t N = f[4], q = (uint64_t)((Wide)(N << 40 | F.v[3] >> 24) * 0xb8aa3b295c17f0bb >> 103);
  Wide c = (Wide)Log2[0] * q >> 64;
  Quad low;
  for (int i = 0; i < 4; ++i) { c += (Wide)Log2[i + 1] * q; low.v[i] = (uint64_t)c; c >>= 64; }
  Quad t;
  if (N != (uint64_t)c + minus(F, low, t)) return false;
  k = (int64_t)q;
  if (neg) {
    if (minus(load(Log2 + 1), t, t)) return false;
    k = -k - 1;
  }
  if (t.v[3] >> 59 >= 23) return false;
  z = expPart(t);
  return true;
}
}
