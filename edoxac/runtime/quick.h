#pragma once
// exp for up to 112 bits: 128 bits behind the point, two tables and a short series, with nothing rounded on the way and all errors counted at the
// end. proofs/EdoxaProofs/Quick.lean proves it for the same steps, and proofs/check.sh compares the balls: change both together.
#include "ball128.h"
#include "quick_tables.h"

namespace quick {

constexpr int64_t MostBits = 112;

// a * b / 2^128, too small by less than 3
inline Wide high(Wide a, Wide b) {
  const uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64), b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
  return (Wide)a1 * b1 + ((Wide)a1 * b0 >> 64) + ((Wide)a0 * b1 >> 64);
}

// e^t * 2^126 for t = T / 2^128 < 23/32, wrong by less than 13. With what the reduction by log 2 adds, the error is below Error
constexpr uint64_t Error = 20;
inline Wide expPart(Wide T) {
  const Wide u = T & (((Wide)1 << 118) - 1);
  Wide a = Inverses[9]; // 1/2 + u/6 + ... + u^9 / 11!
  for (int q = 8; q >= 0; --q) {
    a = Inverses[q] + high(a, u);
  }
  const Wide g = u + high(high(u, u), a), e = high(Exp32[T >> 123], Exp1024[(unsigned)(T >> 118) & 31]);
  return e + high(e, g);
}

// z = e^x for the middle of the ball x, with p bits. False if x is not for this
inline bool exp(const Ball128 &x, int64_t p, Ball128 &z) {
  const int l = ball64::length(x.m);
  if (p > MostBits || !x.m || l + x.e > 20) {
    return false;
  }
  // |x| = N + F / 2^128, cut off
  const int64_t s = x.e + 128;
  const uint64_t N = s <= 0 ? 0 : s >= 128 ? (uint64_t)(x.m << (s - 128)) : (uint64_t)(x.m >> (128 - s));
  const Wide F = s <= -128 || s >= 128 ? 0 : s <= 0 ? x.m >> -s : x.m << s;
  // k is x / log 2, sometimes too small by 1: then the rest is a little more than log 2, for which the tables have room
  const uint64_t k = (uint64_t)((Wide)(N << 40 | (uint64_t)(F >> 88)) * 0xb8aa3b295c17f0bb >> 103);
  const Wide a = (Wide)Log2[0] * k, b = (Wide)Log2[1] * k + (uint64_t)(a >> 64), c = (Wide)Log2[2] * k + (uint64_t)(b >> 64);
  const Wide low = c << 64 | (uint64_t)b;
  if (N != (uint64_t)(c >> 64) + (F < low)) { // never
    return false;
  }
  Wide t = F - low;
  int64_t e = (int64_t)k;
  if (x.neg) {
    const Wide log2 = W(Log2[2], Log2[1]);
    if (t > log2) {
      return false;
    }
    t = log2 - t;
    e = -e - 1;
  }
  return t >> 123 < 23 && ball128::rounded(expPart(t), false, (Wide)Error, e - 126, p + 8, z);
}

} // namespace quick
