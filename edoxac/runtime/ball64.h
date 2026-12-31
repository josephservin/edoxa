// Balls of machine numbers: what the operations of bigint.cc give with 64 bits, to the last bit, if it fits into the words; else nothing,
// and nothing either where they stop the run or report an error. So what is proved of them in proofs/EdoxaProofs/Ball.lean holds here too.
// tests/first_balls_test.edoxa compares. For the first ball of a node, see nodes.cc.
#pragma once

#include <algorithm>
#include <cmath>
#include <cstdint>

// The numbers in [M - R, M + R] * 2^E, where M is m, or -m if neg
struct Ball64 {
  uint64_t m = 0;
  uint32_t r = 0;
  int32_t e = 0;
  bool neg = false;
};

namespace ball64 {

using Wide = unsigned __int128;
inline int length(uint64_t a) { return a ? 64 - __builtin_clzll(a) : 0; }
inline int length(Wide a) { return a >> 64 ? 64 + length((uint64_t)(a >> 64)) : length((uint64_t)a); }
inline Wide shiftRight(Wide a, int64_t k) { return k < 128 ? a >> k : 0; }
inline bool anyBelow(Wide a, int64_t k) { return k >= 128 ? a != 0 : k > 0 && (a & (((Wide)1 << k) - 1)); }
inline Wide shiftUp(Wide a, int64_t k) { return shiftRight(a, k) + anyBelow(a, k); } // a / 2^k, rounded up
// The magnitude of -a or a, shifted to the right: the number is rounded down, as a whole number
inline Wide shiftDown(Wide a, bool neg, int64_t k) { return neg ? shiftUp(a, k) : shiftRight(a, k); }

// a * 2^k / d. False if that takes more than 128 bits. rest: something was cut off
inline bool divide(Wide a, int64_t k, uint64_t d, Wide &q, bool &rest) {
  if (!(a >> 64) && !(d >> 32) && length(a) + k - length(d) < 128) { // the processor divides 64 bits, and more take a call of a function
    q = (uint64_t)a / d;
    uint64_t left = (uint64_t)a % d;
    while (k > 0) {
      const int s = (int)std::min<int64_t>(k, 32);
      const uint64_t up = left << s;
      q = (q << s) + up / d;
      left = up % d;
      k -= s;
    }
    rest = left != 0;
    return true;
  }
  q = a / d;
  uint64_t left = (uint64_t)(a % d);
  while (k > 0) {
    int s = (int)std::min<int64_t>(k, 64);
    if (length(q) + s > 128) {
      return false;
    }
    Wide up = (Wide)left << s;
    q = (q << s) + up / d; // the second one is below 2^s
    left = (uint64_t)(up % d);
    k -= s;
  }
  rest = left != 0;
  return true;
}

// roundTo with 64 bits
inline bool rounded(Wide m, bool neg, Wide r, int64_t e, Ball64 &z) {
  if (int64_t k = std::max(length(m) - 64, length(r) - 32); k > 0) {
    bool exact = !r && !anyBelow(m, k);
    m = shiftDown(m, neg, k);
    r = exact ? 0 : shiftUp(r, k) + 1;
    e += k;
  }
  if ((r && length(r) + e > 0 && 2 * r >= m) || m >> 64 || r >> 32 || e != (int32_t)e) {
    return false;
  }
  z = {(uint64_t)m, (uint32_t)r, (int32_t)e, neg && m};
  return true;
}

inline bool isZero(const Ball64 &b) { return !b.m && !b.r; }
// The exponent for both: the lower one, but so that the longer number has about 66 bits
inline int64_t common(const Ball64 &x, const Ball64 &y) {
  return isZero(x)   ? y.e
         : isZero(y) ? x.e
                     : std::max<int64_t>(std::min(x.e, y.e), std::max((int64_t)x.e + length(x.m), (int64_t)y.e + length(y.m)) - 66);
}
// b to the exponent e = common: to the left by 66 places at most, and then m has no more than 66
inline void move(const Ball64 &b, int64_t e, Wide &m, Wide &r) {
  int64_t k = b.e - e;
  if (isZero(b)) {
    m = r = 0;
  } else if (k >= 0) {
    m = (Wide)b.m << k;
    r = (Wide)b.r << k;
  } else {
    m = shiftDown(b.m, b.neg, -k);
    r = shiftUp(b.r, -k) + 1;
  }
}

// x + y, or x - y if minus, for x > 0 with a number m of 64 bits, and y with one that ends two places lower or more: most
// steps of a long sum. As in add, both get the exponent x.e - 2, but in x these two places are 0. False if it is not that easy
inline bool addBelow(const Ball64 &x, const Ball64 &y, bool minus, Ball64 &z) {
  const int64_t k = (int64_t)x.e - 2 - y.e;
  if (x.neg || !(x.m >> 63) || !y.m || k < 0 || k > 61 || x.e < -((int64_t)1 << 30) || x.e > (int64_t)1 << 30) {
    return false;
  }
  uint64_t r = ((uint64_t)x.r << 2) + ((y.r + ((uint64_t)1 << k) - 1) >> k) + (k > 0), m;
  int up = 2; // so many places are cut off at the end
  if (y.neg != minus) {
    m = x.m - ((y.m >> (k + 2)) + ((y.m & (((uint64_t)4 << k) - 1)) != 0));
    if (m > x.m || !(m >> 63)) {
      return false;
    }
  } else if (__builtin_add_overflow(x.m, y.m >> (k + 2), &m)) {
    m = m >> 1 | (uint64_t)1 << 63;
    up = 3;
  }
  if (!r || r >> 34) { // 0: perhaps nothing at all is cut off
    return false;
  }
  r = ((r + ((uint64_t)1 << up) - 1) >> up) + 1;
  if (r >> 32) {
    return false;
  }
  z = {m, (uint32_t)r, (int32_t)(x.e - 2 + up), false};
  return true;
}
inline bool add(Ball64 x, Ball64 y, bool minus, Ball64 &z) {
  if (addBelow(x, y, minus, z)) {
    return true;
  }
  y.neg = y.neg != minus && y.m;
  const int64_t e = common(x, y);
  Wide a, b, r, s;
  move(x, e, a, r);
  move(y, e, b, s);
  const bool same = x.neg == y.neg;
  return rounded(same ? a + b : a > b ? a - b : b - a, same || a > b ? x.neg : y.neg, r + s, e, z);
}

// min in lib/precise_reals.edoxa: the lower one of the lower ends, and of the upper ones
inline bool smaller(const Ball64 &x, const Ball64 &y, Ball64 &z) {
  const int64_t e = common(x, y);
  Wide a, b, r, s;
  move(x, e, a, r);
  move(y, e, b, s);
  const __int128 m = x.neg ? -(__int128)a : (__int128)a, n = y.neg ? -(__int128)b : (__int128)b;
  const __int128 lo = std::min(m - (__int128)r, n - (__int128)s), hi = std::min(m + (__int128)r, n + (__int128)s), both = lo + hi;
  return rounded(both < 0 ? -(Wide)both : (Wide)both, both < 0, (Wide)(hi - lo), e - 1, z);
}
inline bool larger(Ball64 x, Ball64 y, Ball64 &z) {
  x.neg = !x.neg && x.m;
  y.neg = !y.neg && y.m;
  if (!smaller(x, y, z)) {
    return false;
  }
  z.neg = !z.neg && z.m;
  return true;
}

// sqrt in lib/precise_reals.edoxa. Nothing if 0 may be inside, except for 0 itself
inline bool root(const Ball64 &x, Ball64 &z) {
  if (isZero(x)) {
    z = {};
    return true;
  }
  if (x.neg || x.m <= x.r) {
    return false;
  }
  const int64_t k = 2 * std::max(0, 66 - length(x.m) / 2) + (x.e & 1);
  if (x.r && length((uint64_t)x.r) + k > 126) {
    return false;
  }
  // The root s of a = m * 2^k, cut off. a may have 134 bits, but the difference from s^2 is short, so 128 bits are enough for it.
  // The first s, from the processor, is wrong by about 2^15 at most; one step of Newton leaves a few units, and those are counted
  const Wide a = k < 128 ? (Wide)x.m << k : 0;
  Wide s = (Wide)std::sqrt(std::ldexp((double)x.m, (int)k));
  __int128 left = (__int128)(a - s * s);
  s += (Wide)(left / (__int128)(2 * s));
  left = (__int128)(a - s * s);
  while (left < 0) {
    left += (__int128)(2 * s - 1);
    --s;
  }
  while (left > (__int128)(2 * s)) {
    left -= (__int128)(2 * s + 1);
    ++s;
  }
  const Wide r = x.r ? (((Wide)x.r << k) + s - 1) / s : 0;
  return rounded(s, false, r + (left != 0), (x.e - k) / 2, z);
}

inline bool multiply(const Ball64 &x, const Ball64 &y, Ball64 &z) {
  return rounded((Wide)x.m * y.m, x.neg != y.neg, (Wide)x.m * y.r + (Wide)y.m * x.r + (Wide)x.r * y.r, (int64_t)x.e + y.e, z);
}

inline int goodBits(const Ball64 &b) { return b.r ? std::min(64, length(b.m) - length((uint64_t)b.r) + 34) : 64; } // as in bigint.cc
inline bool divide(const Ball64 &x, const Ball64 &y, Ball64 &z) {
  if (y.m <= y.r) { // 0 may be in it
    return false;
  }
  const int64_t k = std::max(0, std::min(goodBits(x), goodBits(y)) + 2 + length(y.m) - length(x.m));
  Wide m, r = 0;
  bool rest, over;
  if (!divide(x.m, k, y.m, m, rest)) {
    return false;
  }
  // (x.m y.r + y.m x.r) 2^k / (y.m (y.m - y.r)), rounded up. One division after the other gives the same
  if (!y.r && !x.r) {
  } else if (!y.r) {
    if (!divide(x.r, k, y.m, r, over) || r >> 126) {
      return false;
    }
    r += over;
  } else {
    if (!divide((Wide)x.m * y.r + (Wide)y.m * x.r, k, y.m, r, over) || r >> 126) {
      return false;
    }
    r += over;
    const uint64_t d = y.m - y.r;
    r = r / d + (r % d != 0);
  }
  return rounded(m, x.neg != y.neg && m, r + rest, (int64_t)x.e - y.e - k, z);
}

// n / d in lowest terms, d > 0, as ballOfFraction
inline bool fraction(int64_t n, int64_t d, Ball64 &z) {
  const Ball64 x{n < 0 ? 0 - (uint64_t)n : (uint64_t)n, 0, 0, n < 0};
  if (d == 1) {
    z = x;
    return true;
  }
  if (n > 0 && !(n >> 31) && !(d >> 31) && (d & (d - 1))) { // what divide gives: the first 64 digits, cut off, and an error of 2
    int k = length((uint64_t)d) - length((uint64_t)n) + 31;
    k += (uint64_t)n << k < (uint64_t)d << 31;
    const uint64_t a = (uint64_t)n << k, q = a / (uint64_t)d;
    z = {q << 32 | ((a - q * (uint64_t)d) << 32) / (uint64_t)d, 2, -32 - k, false};
    return true;
  }
  return divide(x, {(uint64_t)d, 0, 0, false}, z);
}

} // namespace ball64
