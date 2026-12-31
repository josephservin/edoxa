#pragma once
// exp, log, sin, cos and arctan for up to 112 bits: 128 bits behind the point, tables and a short series, with nothing rounded on the way and all errors counted
// at the end. proofs/EdoxaProofs/Quick.lean, QuickTrig.lean, QuickLog.lean and QuickArctan.lean prove it for the same steps, and proofs/check.sh compares the balls: change both together.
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

// sin u * 2^128 for u = U / 2^128 < 2^-10, with the terms up to u^9; wrong by less than 8
inline Wide sinSmall(Wide U) {
  const Wide v = high(U, U);
  const Wide a = Inverses[1] - high(Inverses[3] - high(Inverses[5] - high(Inverses[7], v), v), v); // 1/3! - u^2/5! + u^4/7! - u^6/9!
  return U - high(high(U, v), a);
}

// s = sin t * 2^126 and c = cos t * 2^126 for t = T / 2^128 < 26/32, wrong by less than Error
inline void trigPart(Wide T, Wide &s, Wide &c) {
  const Wide u = T & (((Wide)1 << 118) - 1), a = sinSmall(u), h = sinSmall(u >> 1), b = 2 * high(h, h); // b = 1 - cos u = 2 sin^2 (u/2)
  const unsigned i = (unsigned)(T >> 123), j = (unsigned)(T >> 118) & 31;
  const Wide s1 = high(Sin32[i], Cos1024[j]) + high(Cos32[i], Sin1024[j]), c1 = high(Cos32[i], Cos1024[j]) - high(Sin32[i], Sin1024[j]);
  s = s1 - high(s1, b) + high(c1, a);
  c = c1 - high(c1, b) - high(s1, a);
}

// Sine and cosine of the middle of the ball x, with p bits. False if x is not for this
inline bool sinCos(const Ball128 &x, int64_t p, Ball128 &sine, Ball128 &cosine) {
  const int l = ball64::length(x.m);
  if (p > MostBits || !x.m || l + x.e > 20 || l + x.e < p - 118) { // a small angle has too few bits here
    return false;
  }
  const int64_t s = x.e + 128; // |x| = N + F / 2^128, cut off
  const uint64_t N = s <= 0 ? 0 : s >= 128 ? (uint64_t)(x.m << (s - 128)) : (uint64_t)(x.m >> (128 - s));
  const Wide F = s <= -128 || s >= 128 ? 0 : s <= 0 ? x.m >> -s : x.m << s;
  // the nearest number k of quarter turns, and what is left: at most a little more than pi / 4
  const uint64_t k = (uint64_t)(((Wide)(N << 40 | (uint64_t)(F >> 88)) * 0xa2f9836e4e441529 + ((Wide)1 << 103)) >> 104);
  const Wide a = (Wide)Quarter[0] * (2 * k), b = (Wide)Quarter[1] * (2 * k) + (uint64_t)(a >> 64),
             c = (Wide)Quarter[2] * (2 * k) + (uint64_t)(b >> 64);
  const Wide low = c << 64 | (uint64_t)b;
  const uint64_t M = (uint64_t)(c >> 64);
  const bool under = N < M || (N == M && F < low);
  const Wide T = under ? low - F : F - low;
  if ((under ? M - N - (low < F) : N - M - (F < low)) || T >> 123 >= 26) { // never
    return false;
  }
  Wide u, v;
  trigPart(T, u, v);
  const bool turned = k & 1, first = turned ? false : under, second = turned ? !under : false; // (s, c), (c, -s), (-s, -c), (-c, s)
  const bool half = k >> 1 & 1;
  return ball128::rounded(turned ? v : u, (first != half) != x.neg, (Wide)Error, -126, p + 8, sine) &&
         ball128::rounded(turned ? u : v, second != half, (Wide)Error, -126, p + 8, cosine);
}

// log (2 / x) * 2^128 for x = A / 2^127 between 1 and 2, wrong by about 2^-51. Nothing depends on that: log below measures the error
inline Wide logGuess(Wide A) {
  const uint64_t a = (uint64_t)(A >> 64);
  const unsigned i = (unsigned)(a >> 57) & 63;
  const auto times = [](int64_t x, int64_t y) { return (int64_t)((__int128)x * y >> 62); };
  const int64_t one = (int64_t)1 << 62, r = (int64_t)(((__int128)((Wide)a * ((1u << 23) / (129 + 2 * i))) - ((__int128)1 << 79)) >> 17);
  int64_t s = one / 6; // log (1 + r) = r - r^2/2 + ... - r^6/6
  for (int j = 5; j >= 1; --j) {
    s = one / j - times(r, s);
  }
  return (Wide)std::max<int64_t>(0, LogNear[i] - times(r, s)) << 66;
}

// rest = (d - d^2/2) * 2^128 for x e^t = 1 + d, x = A / 2^128 and t = T / 2^128. False if d is not small
inline bool logRest(Wide A, Wide T, __int128 &rest) {
  if (T >> 123 >= 23) {
    return false;
  }
  const __int128 d = (__int128)high(A, expPart(T)) - ((__int128)1 << 126);
  const Wide size = d < 0 ? -(Wide)d : (Wide)d;
  if (size >> 82) {
    return false;
  }
  const uint64_t q = (uint64_t)(size >> 30);
  rest = 4 * (d - (__int128)((Wide)q * q >> 67));
  return true;
}

// z = log x for the middle of the ball x > 0, with p bits. False if x is not for this
inline bool log(const Ball128 &x, int64_t p, Ball128 &z) {
  const int l = ball64::length(x.m);
  const int64_t k = l + x.e;
  if (p > MostBits || !x.m || k > 1048576 || k < -1048576) {
    return false;
  }
  // x = 2^k A / 2^128. With x e^t = 2^k (1 + d), log x is k log 2 - t + d - d^2/2, and d^3 is too small to matter
  const Wide A = x.m << (128 - l), T = logGuess(A);
  const uint64_t n = (uint64_t)(k < 0 ? -k : k);
  __int128 rest;
  if (!logRest(A, T, rest)) { // never
    return false;
  }
  const Wide a = (Wide)Log2[0] * n, b = (Wide)Log2[1] * n + (uint64_t)(a >> 64), c = (Wide)Log2[2] * n + (uint64_t)(b >> 64);
  using ball128::Long, ball128::minus, ball128::plus;
  Long s{c >> 64, c << 64 | (uint64_t)b}; // below 0 as in two's complement
  if (k < 0) {
    s = minus({0, 0}, s);
  }
  s = plus(minus(s, {0, T}), {rest < 0 ? ~(Wide)0 : 0, (Wide)rest});
  const bool neg = s.hi >> 127;
  return ball128::rounded(neg ? minus({0, 0}, s) : s, neg, Long{0, 4 * Error}, -128, p + 8, z);
}

// arctan (v / u) * 2^128 for V <= U, the highest halves of v and u, where U has its highest bit set; wrong by about 2^-50. Nothing depends on that: arctan
// below measures the error
inline Wide arctanGuess(uint64_t U, uint64_t V) {
  const uint64_t i = ((V >> 32) * 64 + (U >> 33)) / (U >> 32);
  const auto times = [](int64_t x, int64_t y) { return (int64_t)((__int128)x * y >> 62); };
  // w = (v/u - i/64) / (1 + v/u i/64), and arctan w = w - w^3/3 + w^5/5 - w^7/7
  const int64_t w = (int64_t)(((__int128)((Wide)V * 64) - (__int128)((Wide)U * i)) * ((__int128)1 << 54) / (__int128)(((Wide)U * 64 + (Wide)V * i) >> 8));
  const int64_t one = (int64_t)1 << 62, v = times(w, w), s = one / 3 - times(v, one / 5 - times(v, one / 7));
  return (Wide)std::max<int64_t>(0, ArctanNear[i] + (w - times(w, times(v, s)))) << 66;
}

// The point (a, b), a = A / 2^128 <= 1/2 and b = B / 2^128 <= 1, turned back by y = t = T / 2^128, or pi/2 - t if over, is (d, e), and the angle of (a, b) is y + e/d;
// the cube of e/d is too small to matter. q = |e/d| * 2^128; below: is e below 0? False if t is not near enough
inline bool arctanTurn(Wide A, Wide B, bool over, Wide T, Wide &q, bool &below) {
  if (T >> 123 >= 26) { // never
    return false;
  }
  Wide s, c;
  trigPart(T, s, c); // S / 2^126 = sin y and C / 2^126 = cos y
  const Wide S = over ? c : s, C = over ? s : c;
  const Wide D = high(A, C) + high(B, S), up = high(B, C), down = high(A, S), size = up < down ? down - up : up - down;
  bool rest;
  below = up < down;
  return D >> 120 >= 31 && !(size >> 82) && ball128::divide({size, 0}, D, q, rest);
}

// z = arctan x for the middle of the ball x, with p bits. False if x is not for this
constexpr uint64_t ArctanError = 320;
inline bool arctan(const Ball128 &x, int64_t p, Ball128 &z) {
  const int64_t l = ball64::length(x.m) + x.e;
  if (p > MostBits || !x.m || l > 64 || l < p - 116) { // a small number has too few bits here
    return false;
  }
  // |x| = b / a with a = A / 2^128 <= 1/2 and b = B / 2^128 < 1, cut off; one of them is at least 1/2
  const int64_t j = std::max<int64_t>(l, 1), k = x.e + 128 - j;
  const Wide A = (Wide)1 << (128 - j), B = k >= 0 ? x.m << k : k > -128 ? x.m >> -k : 0;
  const bool over = B > A;
  const Wide T = arctanGuess((uint64_t)((over ? B : A) >> 64), (uint64_t)((over ? A : B) >> 64));
  Wide q;
  bool below;
  if (!arctanTurn(A, B, over, T, q, below)) { // never
    return false;
  }
  using ball128::Long, ball128::minus, ball128::plus;
  const Long quarter{1, W(Quarter[2], Quarter[1]) << 1 | Quarter[0] >> 63};
  const Long y = over ? minus(quarter, {0, T}) : Long{0, T}, all = below ? minus(y, {0, q}) : plus(y, {0, q});
  return !(all.hi >> 127) && ball128::rounded(all, x.neg, Long{0, ArctanError}, -128, p + 8, z);
}

} // namespace quick
