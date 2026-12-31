#pragma once
// exp, log, sin, cos and arctan for up to 244 bits, where quick.h ends: the same steps with 256 bits behind the point and longer series, and for exp one table more.
// proofs/EdoxaProofs/QuickExp256.lean, QuickTrig256.lean, QuickLog256.lean and QuickArctan256.lean prove it for the same steps, and proofs/check.sh compares the balls: change both together.
#include "mag.h"
#include "quick.h"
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

// |x| * 2^256 = N * 2^256 + F, cut off, for x = m * 2^e; m has n limbs, and the last is not 0. False if x is 0, too long or not below 2^20
inline bool fixed(const uint64_t *m, size_t n, int64_t e, Quad &F, uint64_t &N) {
  if (!n || n > 4 || e < -((int64_t)1 << 40) || e > 20 || (int64_t)(n - 1) * 64 + ball64::length(m[n - 1]) + e > 20) {
    return false;
  }
  uint64_t f[5] = {}; // the limbs of m * 2^(e + 256)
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
  F = {{f[0], f[1], f[2], f[3]}};
  N = f[4];
  return true;
}
// c * k / 2^64 for a number c of 5 limbs: the lower 256 bits. What is above goes into top
inline Quad times(const uint64_t (&c)[5], uint64_t k, uint64_t &top) {
  Wide a = (Wide)c[0] * k >> 64;
  Quad z;
  for (int i = 0; i < 4; ++i) {
    a += (Wide)c[i + 1] * k;
    z.v[i] = (uint64_t)a;
    a >>= 64;
  }
  top = (uint64_t)a;
  return z;
}

// z = e^x * 2^(254 - k) for x = m * 2^e, or -m * 2^e if neg. False if x is not for this
inline bool exp(const uint64_t *m, size_t n, int64_t e, bool neg, Quad &z, int64_t &k) {
  Quad F, t;
  uint64_t N, M;
  if (!fixed(m, n, e, F, N)) {
    return false;
  }
  // q is x / log 2, sometimes too small by 1: then the rest is a little more than log 2, for which the tables have room
  const uint64_t q = (uint64_t)((Wide)(N << 40 | F.v[3] >> 24) * 0xb8aa3b295c17f0bb >> 103);
  const Quad low = times(Log2, q, M), log2{{Log2[1], Log2[2], Log2[3], Log2[4]}};
  if (N != M + minus(F, low, t)) { // never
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

// sin u * 2^256 for u = U / 2^256 < 2^-10, with the terms up to u^19; wrong by less than 11
inline Quad sinSmall(const Quad &U) {
  const Quad v = high(U, U);
  Quad a = OddInverses[8], z; // 1/3! - u^2/5! + ... + u^16/19!
  for (int q = 7; q >= 0; --q) {
    minus(OddInverses[q], high(a, v), a);
  }
  minus(U, high(high(U, v), a), z);
  return z;
}

// s = sin t * 2^254 and c = cos t * 2^254 for t = T / 2^256 < 26/32, wrong by less than Error
inline void trigPart(const Quad &T, Quad &s, Quad &c) {
  const uint64_t top = T.v[3];
  const Quad &s1 = Sin32[top >> 59], &c1 = Cos32[top >> 59], &s2 = Sin1024[top >> 54 & 31], &c2 = Cos1024[top >> 54 & 31];
  Quad u = T, half;
  u.v[3] &= ((uint64_t)1 << 54) - 1;
  for (int i = 0; i < 4; ++i) {
    half.v[i] = u.v[i] >> 1 | (i < 3 ? u.v[i + 1] << 63 : 0);
  }
  const Quad a = sinSmall(u), h = sinSmall(half), h2 = high(h, h), b = plus(h2, h2); // b = 1 - cos u = 2 sin^2 (u/2)
  const Quad s3 = plus(high(s1, c2), high(c1, s2));
  Quad c3;
  minus(high(c1, c2), high(s1, s2), c3);
  minus(s3, high(s3, b), s);
  s = plus(s, high(c3, a));
  minus(c3, high(c3, b), c);
  minus(c, high(s3, a), c);
}

// The sine and the cosine of x = m * 2^e, or -m * 2^e if neg, * 2^254, without their signs, for p bits. False if x is not for this
inline bool sinCos(const uint64_t *m, size_t n, int64_t e, bool neg, int64_t p, Quad &sine, bool &below, Quad &cosine, bool &left) {
  Quad F, T;
  uint64_t N, M;
  if (!fixed(m, n, e, F, N) || (int64_t)(n - 1) * 64 + ball64::length(m[n - 1]) + e < p - 244) { // a small angle has too few bits here
    return false;
  }
  // the nearest number k of quarter turns, and what is left: at most a little more than pi / 4
  const uint64_t k = (uint64_t)(((Wide)(N << 40 | F.v[3] >> 24) * 0xa2f9836e4e441529 + ((Wide)1 << 103)) >> 104);
  const Quad low = times(Quarter, 2 * k, M);
  uint64_t rest = N - M - minus(F, low, T);
  const bool under = rest >> 63;
  if (under) {
    rest = M - N - minus(low, F, T);
  }
  if (rest || T.v[3] >> 59 >= 26) { // never
    return false;
  }
  Quad u, v;
  trigPart(T, u, v);
  const bool turned = k & 1, half = k >> 1 & 1; // (s, c), (c, -s), (-s, -c), (-c, s)
  sine = turned ? v : u;
  cosine = turned ? u : v;
  below = ((!turned && under) != half) != neg;
  left = (turned && !under) != half;
  return true;
}

// s + a or s - a for a number s of 5 limbs, below 0 as in two's complement
inline void add(uint64_t (&s)[5], const Quad &a, bool subtract) {
  Wide c = subtract;
  for (int i = 0; i < 5; ++i) {
    const uint64_t b = i < 4 ? a.v[i] : 0;
    c += (Wide)s[i] + (subtract ? ~b : b);
    s[i] = (uint64_t)c;
    c >>= 64;
  }
}

// z = log x * 2^256 for x = m * 2^e > 0, wrong by less than LogError, for p bits. False if x is not for this; log 1 is not, it is exact
constexpr uint64_t LogError = 240;
inline bool log(const uint64_t *m, size_t n, int64_t e, int64_t p, uint64_t (&z)[5], bool &neg) {
  if (!n || n > 4 || e < -((int64_t)1 << 40) || e > (int64_t)1 << 40) {
    return false;
  }
  const int64_t l = (int64_t)(n - 1) * 64 + ball64::length(m[n - 1]), k = l + e;
  if (k > 1048576 || k < -1048576) {
    return false;
  }
  // x = 2^k A / 2^256. The first t is that of quick.h, the second is right to about 120 bits, and then log x is k log 2 - t + d - d^2/2 as there
  Quad A{};
  const int bits = (int)((256 - l) & 63);
  for (size_t i = 0; i < n; ++i) {
    A.v[4 - n + i] = m[i] << bits | (bits && i ? m[i - 1] >> (64 - bits) : 0);
  }
  if (k == 1 && !(A.v[0] | A.v[1] | A.v[2] | A.v[3] << 1)) {
    return false;
  }
  const Wide top = (Wide)A.v[3] << 64 | A.v[2], T = quick::logGuess(top);
  __int128 rest;
  if (!quick::logRest(top, T, rest)) { // never
    return false;
  }
  const Wide t = rest > 0 && (Wide)rest > T ? 0 : T - (Wide)rest;
  if (t >> 123 >= 23) { // never
    return false;
  }
  const Quad t2{{0, 0, (uint64_t)t, (uint64_t)(t >> 64)}}, one{{0, 0, 0, (uint64_t)1 << 62}}, y = high(A, expPart(t2));
  Quad d;
  const bool below = minus(y, one, d);
  if (below) {
    minus(one, y, d);
  }
  if (d.v[3] || d.v[2] >> 16) { // never
    return false;
  }
  const uint64_t q = d.v[2] << 48 | d.v[1] >> 16;
  uint64_t M;
  const Quad low = times(Log2, (uint64_t)(k < 0 ? -k : k), M), square{{(uint64_t)((Wide)q * q >> 95) * 4, 0, 0, 0}};
  uint64_t s[5] = {0, 0, 0, 0, k < 0 ? -M : M};
  add(s, low, k < 0);
  add(s, t2, true);
  d = plus(d, d);
  add(s, plus(d, d), below);
  add(s, square, true);
  neg = s[4] >> 63;
  if (neg) {
    uint64_t c = 1;
    for (uint64_t &a : s) {
      a = ~a + c;
      c = c && !a;
    }
  }
  int length = 5;
  while (length && !s[length - 1]) {
    --length;
  }
  std::copy(s, s + 5, z);
  return length && 64 * (length - 1) + ball64::length(s[length - 1]) >= p + 12; // next to 1 too few bits are left here
}

// z = arctan x * 2^256 for x = m * 2^e > 0, wrong by less than ArctanError, for p bits. False if x is not for this
constexpr uint64_t ArctanError = 540;
inline bool arctan(const uint64_t *m, size_t n, int64_t e, int64_t p, uint64_t (&z)[5]) {
  if (!n || n > 4 || e < -((int64_t)1 << 39) || e > (int64_t)1 << 39) {
    return false;
  }
  const int64_t l = (int64_t)(n - 1) * 64 + ball64::length(m[n - 1]) + e, j = std::max<int64_t>(l, 1);
  Quad A{}, B;
  uint64_t none;
  if (l > 64 || l < p - 244 || !fixed(m, n, e - j, B, none)) { // a small number has too few bits here
    return false;
  }
  // x = b / a with a = A / 2^256 <= 1/2 and b = B / 2^256 < 1, cut off; one of them is at least 1/2. t is the angle of the smaller by the larger one: the first is
  // that of quick.h, the second is right to about 118 bits; and then arctan x is y + e/d as there, with y = t or pi/2 - t
  A.v[3] = (uint64_t)1 << (64 - j);
  const bool over = B.v[3] > A.v[3] || (B.v[3] == A.v[3] && (B.v[2] | B.v[1] | B.v[0]));
  const Quad &U = over ? B : A, &V = over ? A : B;
  const Wide T = quick::arctanGuess(U.v[3], V.v[3]);
  Wide r;
  bool below;
  if (!quick::arctanTurn((Wide)U.v[3] << 64 | U.v[2], (Wide)V.v[3] << 64 | V.v[2], false, T, r, below) || (below && r > T)) { // never
    return false;
  }
  const Wide t = below ? T - r : T + r;
  if (t >> 123 >= 26) { // never
    return false;
  }
  const Quad t2{{0, 0, (uint64_t)t, (uint64_t)(t >> 64)}};
  Quad s, c, E;
  trigPart(t2, s, c);
  const Quad &S = over ? c : s, &C = over ? s : c;
  const Quad D = plus(high(A, C), high(B, S)), up = high(B, C), down = high(A, S);
  below = minus(up, down, E);
  if (below) {
    minus(down, up, E);
  }
  if (D.v[3] >> 56 < 31 || E.v[3] || E.v[2] >> 16) { // never
    return false;
  }
  // E * 2^256 / D, both moved up until the highest bit of D is set
  const int k = __builtin_clzll(D.v[3]); // 1 to 3
  uint64_t u[7] = {0, 0, 0, 0, E.v[0] << k, E.v[1] << k | E.v[0] >> (64 - k), E.v[2] << k | E.v[1] >> (64 - k)}, d[4], q[3];
  for (int i = 0; i < 4; ++i) {
    d[i] = D.v[i] << k | (i ? D.v[i - 1] >> (64 - k) : 0);
  }
  mag::divSchool(q, u, d, 4, 3);
  for (int i = 0; i < 4; ++i) {
    z[i] = over ? Quarter[i + 1] << 1 | Quarter[i] >> 63 : t2.v[i];
  }
  z[4] = over ? Quarter[4] >> 63 : 0;
  if (over) {
    add(z, t2, true);
  }
  add(z, {{q[0], q[1], q[2], 0}}, below);
  return !(z[4] >> 63);
}

} // namespace quick256
