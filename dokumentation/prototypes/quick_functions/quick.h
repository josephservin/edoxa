// PROTOTYPE of "The functions with few places" in PLAN.md: e^x in 128-bit fixed point, by two tables and 11 terms. tables.h is written by gen.cc,
// test.cc compares with Arb (both need FLINT 3, and test.cc also -Iedoxac/runtime)
#include "ball128.h"
#include "tables.h"
namespace quick {
using ball128::Wide;
inline Wide high(Wide a, Wide b) { // a b / 2^128, too small by less than 3
  const uint64_t a0=(uint64_t)a,a1=(uint64_t)(a>>64),b0=(uint64_t)b,b1=(uint64_t)(b>>64);
  return (Wide)a1*b1+(uint64_t)(((Wide)a1*b0)>>64)+(uint64_t)(((Wide)a0*b1)>>64);
}
inline bool exp(const Ball128 &x, int64_t p, Ball128 &z) {
  constexpr int64_t W = 128;
  const int64_t b = ball128::length(x.m) + x.e;
  if (p > 112 || b > 20 || ball64::length((uint64_t)x.r) + x.e > -2 || x.e < -400) return false;
  uint64_t n = 0; Wide f; // |x| = n + f / 2^128, cut off
  const int64_t s = x.e + W;
  if (s <= 0) f = -s >= 128 ? 0 : x.m >> -s; else { n = s >= 128 ? (uint64_t)(x.m << (s - 128)) : (uint64_t)(x.m >> (128 - s)); f = s >= 128 ? 0 : x.m << s; }
  int64_t k = (int64_t)(((double)n + (double)(uint64_t)(f >> 64) * 0x1p-64) * 1.4426950408889634);
  auto times = [](int64_t k, uint64_t &hi) -> Wide { // k log 2, too small by less than 1
    const Wide a = (Wide)Log2[0] * (uint64_t)k, b = (Wide)Log2[1] * (uint64_t)k + (uint64_t)(a >> 64), c = (Wide)Log2[2] * (uint64_t)k + (uint64_t)(b >> 64);
    hi = (uint64_t)(c >> 64); return (Wide)(uint64_t)c << 64 | (uint64_t)b; };
  uint64_t h; Wide l = times(k, h), t = f - l; uint64_t left = n - h - (f < l);
  const Wide log2 = (Wide)Log2[2] << 64 | Log2[1];
  if (left == ~(uint64_t)0) { t += log2; --k; } else if (left || t >= log2) { t -= log2; ++k; }
  if (x.neg) { t = log2 - t; k = -k - 1; }
  const int i = (int)(t >> 123), j = (int)(t >> 118) & 31;
  const Wide u = t & (((Wide)1 << 118) - 1);
  Wide a = Factorials[11];
  for (int q = 10; q > 1; --q) a = Factorials[q] + high(a, u);
  const Wide g = u + high(high(u, u), a); // e^u - 1
  Wide e = high(Exp32[i], Exp1024[j]) << 1; e += high(e, g);
  // e / 2^127, wrong by less than 32
  Ball128 y; if (!ball128::rounded(e, false, (Wide)32, k - 127, p + 4 < 120 ? p + 4 : 120, y)) return false;
  if (!x.r) return ball128::rounded(e, false, (Wide)32, k - 127, p, z);
  Ball128 c{1, 0, 0, false}, d{0, x.r, x.e + 1, false}, o;
  return ball128::add(c, d, false, p, o) && ball128::multiply(y, o, p, z);
}
}
