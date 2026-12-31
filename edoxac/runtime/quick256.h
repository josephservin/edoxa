#pragma once
// exp for up to 244 bits, where quick.h ends: the same steps with 256 bits behind the point, one table more and a longer series.
// proofs/EdoxaProofs/QuickExp256.lean proves it for the same steps, and proofs/check.sh compares the balls: change both together.
#include "ball64.h"
#include "quick256_tables.h"

namespace quick256 {

using ball64::Wide;
constexpr int64_t MostBits = 244;

inline Quad plus(const Quad &a, const Quad &b) {
  Quad z;
  Wide c = 0;
  for (int i = 0; i < 4; ++i) {
    c += (Wide)a.v[i] + b.v[i];
    z.v[i] = (uint64_t)c;
    c >>= 64;
  }
  return z;
}
// z = a - b. Is something borrowed?
inline bool minus(const Quad &a, const Quad &b, Quad &z) {
  uint64_t c = 0;
  for (int i = 0; i < 4; ++i) {
    const Wide d = (Wide)a.v[i] - b.v[i] - c;
    z.v[i] = (uint64_t)d;
    c = (uint64_t)(d >> 64) & 1;
  }
  return c;
}

// a * b / 2^256, too small by less than 7: only the products of the limbs i and j with i + j >= 3, and of those with i + j = 3 the upper halves
inline Quad high(const Quad &a, const Quad &b) {
  const auto m = [&](int i, int j) { return (Wide)a.v[i] * b.v[j]; };
  const Wide p31 = m(3, 1), p22 = m(2, 2), p13 = m(1, 3), p32 = m(3, 2), p23 = m(2, 3), p33 = m(3, 3);
  Wide c = (m(3, 0) >> 64) + (m(2, 1) >> 64) + (m(1, 2) >> 64) + (m(0, 3) >> 64);
  Quad z;
  c += (Wide)(uint64_t)p31 + (uint64_t)p22 + (uint64_t)p13;
  z.v[0] = (uint64_t)c;
  c = (c >> 64) + (p31 >> 64) + (p22 >> 64) + (p13 >> 64) + (uint64_t)p32 + (uint64_t)p23;
  z.v[1] = (uint64_t)c;
  c = (c >> 64) + (p32 >> 64) + (p23 >> 64) + (uint64_t)p33;
  z.v[2] = (uint64_t)c;
  z.v[3] = (uint64_t)(c >> 64) + (uint64_t)(p33 >> 64);
  return z;
}

// e^t * 2^254 for t = T / 2^256 < 23/32. With what the reduction by log 2 adds, the error is below Error
constexpr uint64_t Error = 56;
inline Quad expPart(const Quad &T) {
  const uint64_t top = T.v[3];
  Quad u = T, a = Inverses[12]; // 1/2 + u/6 + ... + u^12 / 14!
  u.v[3] &= ((uint64_t)1 << 49) - 1;
  for (int q = 11; q >= 0; --q) {
    a = plus(Inverses[q], high(a, u));
  }
  const Quad g = plus(u, high(high(u, u), a)), e = high(high(Exp32[top >> 59], Exp1024[top >> 54 & 31]), Exp32768[top >> 49 & 31]);
  const Quad z = plus(e, high(e, g));
  return plus(z, z);
}

// z = e^x * 2^(254 - k) for x = m * 2^e, or -m * 2^e if neg; m has n limbs, and the last is not 0. False if x is not for this
inline bool exp(const uint64_t *m, size_t n, int64_t e, bool neg, Quad &z, int64_t &k) {
  if (!n || n > 4 || e < -((int64_t)1 << 40) || e > 20 || (int64_t)(n - 1) * 64 + ball64::length(m[n - 1]) + e > 20) {
    return false;
  }
  // |x| = N + F / 2^256, cut off: the limbs of m * 2^(e + 256)
  uint64_t f[5] = {};
  const int64_t up = e + 256, limbs = up >> 6;
  const int bits = (int)(up & 63);
  for (size_t i = 0; i < n; ++i) {
    const int64_t at = (int64_t)i + limbs;
    if (at >= 0 && at < 5) {
      f[at] |= m[i] << bits;
    }
    if (bits && at + 1 >= 0 && at + 1 < 5) {
      f[at + 1] |= m[i] >> (64 - bits);
    }
  }
  const Quad F{{f[0], f[1], f[2], f[3]}}, log2{{Log2[1], Log2[2], Log2[3], Log2[4]}};
  // q is x / log 2, sometimes too small by 1: then the rest is a little more than log 2, for which the tables have room
  const uint64_t N = f[4], q = (uint64_t)((Wide)(N << 40 | F.v[3] >> 24) * 0xb8aa3b295c17f0bb >> 103);
  Wide c = (Wide)Log2[0] * q >> 64;
  Quad low, t;
  for (int i = 0; i < 4; ++i) {
    c += (Wide)Log2[i + 1] * q;
    low.v[i] = (uint64_t)c;
    c >>= 64;
  }
  if (N != (uint64_t)c + minus(F, low, t)) { // never
    return false;
  }
  k = (int64_t)q;
  if (neg) {
    if (minus(log2, t, t)) {
      return false;
    }
    k = -k - 1;
  }
  if (t.v[3] >> 59 >= 23) {
    return false;
  }
  z = expPart(t);
  return true;
}

} // namespace quick256
