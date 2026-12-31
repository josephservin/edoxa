// Balls with 4 to 120 bits, in machine numbers: what the operations of bigint.cc, and min, max and sqrt of lib/precise_reals.edoxa, give
// with so many bits, to the last bit; else nothing, where a number does not fit and where they stop the run or report an error, and then those
// are asked. So what is proved of them in proofs/EdoxaProofs/Ball.lean holds here too. Most runs for up to 30 places need no more bits.
// For the runs of nodes.cc; tests/ball128_test.cc compares. The names are those of ball64.h, which does the same for the first balls.
#pragma once

#include "ball64.h"

// The numbers in [M - R, M + R] * 2^E, where M is m, or -m if neg. m is below 2^120, r below 2^32
struct Ball128 {
  unsigned __int128 m = 0;
  uint32_t r = 0;
  int64_t e = 0;
  bool neg = false;
};

namespace ball128 {

using ball64::length, ball64::anyBelow, ball64::shiftDown, ball64::shiftUp, ball64::Wide;
constexpr int64_t MostBits = 120, MostExponent = (int64_t)1 << 40; // so that no sum of exponents overflows

// 256 bits
struct Long {
  Wide hi, lo;
};
inline int length(Long a) { return a.hi ? 128 + length(a.hi) : length(a.lo); }
inline Long product(Wide a, Wide b) {
  const uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64), b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
  const Wide low = (Wide)a0 * b0, p = (Wide)a0 * b1, q = (Wide)a1 * b0;
  const Wide mid = (low >> 64) + (uint64_t)p + (uint64_t)q;
  return {(Wide)a1 * b1 + (p >> 64) + (q >> 64) + (mid >> 64), mid << 64 | (uint64_t)low};
}
inline Long plus(Long a, Long b) {
  const Wide lo = a.lo + b.lo;
  return {a.hi + b.hi + (lo < a.lo), lo};
}
inline Long minus(Long a, Long b) { return {a.hi - b.hi - (a.lo < b.lo), a.lo - b.lo}; }
inline bool less(Long a, Long b) { return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo; }
inline Long shiftedLeft(Long a, int64_t k) { // k < 256
  return k == 0 ? a : k >= 128 ? Long{a.lo << (k - 128), 0} : Long{a.hi << k | a.lo >> (128 - k), a.lo << k};
}
inline Long shiftedRight(Long a, int64_t k) { // k < 256
  return k == 0 ? a : k >= 128 ? Long{0, a.hi >> (k - 128)} : Long{a.hi >> k, a.lo >> k | a.hi << (128 - k)};
}
inline bool anyBelow(Long a, int64_t k) { return k >= 128 ? a.lo || anyBelow(a.hi, k - 128) : anyBelow(a.lo, k); }

// roundTo. The lengths of m and of r are below 256
inline bool finished(Wide m, bool neg, Wide r, int64_t e, Ball128 &z) {
  if ((r && length(r) + e > 0 && (r >> 32 || 2 * r >= m)) || r >> 32 || m >> MostBits || e > MostExponent || e < -MostExponent) {
    return false;
  }
  z = {m, (uint32_t)r, e, neg && m};
  return true;
}
inline bool rounded(Wide m, bool neg, Wide r, int64_t e, int64_t bits, Ball128 &z) {
  if (int64_t k = std::max<int64_t>(length(m) - bits, length(r) - 32); k > 0) {
    const bool exact = !r && !anyBelow(m, k);
    m = shiftDown(m, neg, k);
    r = exact ? 0 : shiftUp(r, k) + 1;
    e += k;
  }
  return finished(m, neg, r, e, z);
}
inline bool rounded(Long m, bool neg, Long r, int64_t e, int64_t bits, Ball128 &z) {
  if (int64_t k = std::max<int64_t>(length(m) - bits, length(r) - 32); k > 0) {
    const bool rest = anyBelow(m, k), exact = !r.hi && !r.lo && !rest, over = anyBelow(r, k);
    m = shiftedRight(m, k);
    m.lo += neg && rest; // at most 2^bits
    r = shiftedRight(r, k);
    r.lo = exact ? 0 : r.lo + over + 1;
    e += k;
  }
  return !m.hi && !r.hi && finished(m.lo, neg, r.lo, e, z);
}

inline bool isZero(const Ball128 &b) { return !b.m && !b.r; }
// The exponent for both, as in addBalls
inline int64_t common(const Ball128 &x, const Ball128 &y, int64_t bits) {
  return isZero(x)   ? y.e
         : isZero(y) ? x.e
                     : std::max(std::min(x.e, y.e), std::max(x.e + length(x.m), y.e + length(y.m)) - bits - 2);
}
// b with the exponent e. Then m has no more than 122 bits; false if r has more
inline bool move(const Ball128 &b, int64_t e, Wide &m, Wide &r) {
  const int64_t k = b.e - e;
  if (isZero(b)) {
    m = r = 0;
  } else if (k >= 0) {
    if (length(b.m) + k > 122 || length((Wide)b.r) + k > 122) {
      return false;
    }
    m = b.m << k;
    r = (Wide)b.r << k;
  } else {
    m = shiftDown(b.m, b.neg, -k);
    r = shiftUp((Wide)b.r, -k) + 1;
  }
  return true;
}

// As ball64::addBelow, for 64 bits or more, all of which x has, and y does not begin higher
inline bool addBelow(const Ball128 &x, const Ball128 &y, bool minus, int64_t bits, Ball128 &z) {
  const int64_t k = x.e - 2 - y.e;
  if (x.neg || bits < 64 || x.m >> (bits - 1) != 1 || !y.m || k < 0 || k > 125 || length(y.m) - k > bits + 2) {
    return false;
  }
  uint64_t r = ((uint64_t)x.r << 2) + (k < 32 ? (y.r + ((uint64_t)1 << k) - 1) >> k : y.r != 0) + (k > 0);
  const Wide b = y.m >> (k + 2);
  Wide m;
  int up = 2;
  if (y.neg != minus) {
    m = x.m - b - (y.m != b << (k + 2));
    if (m >> (bits - 1) != 1) {
      return false;
    }
  } else {
    m = x.m + b;
    if (m >> bits) {
      m >>= 1;
      up = 3;
    }
  }
  if (!r || r >> 34) { // 0: perhaps nothing at all is cut off
    return false;
  }
  r = ((r + ((uint64_t)1 << up) - 1) >> up) + 1;
  if (r >> 32 || x.e > MostExponent - 1 || x.e < -MostExponent) {
    return false;
  }
  z = {m, (uint32_t)r, x.e - 2 + up, false};
  return true;
}
inline bool add(const Ball128 &x, Ball128 y, bool minus, int64_t bits, Ball128 &z) {
  if (addBelow(x, y, minus, bits, z)) {
    return true;
  }
  y.neg = y.neg != minus && y.m;
  const int64_t e = common(x, y, bits);
  Wide a, b, r, s;
  if (!move(x, e, a, r) || !move(y, e, b, s)) {
    return false;
  }
  const bool same = x.neg == y.neg;
  return rounded(same ? a + b : a > b ? a - b : b - a, same || a > b ? x.neg : y.neg, r + s, e, bits, z);
}

// min: the lower one of the lower ends, and of the upper ones
inline bool smaller(const Ball128 &x, const Ball128 &y, int64_t bits, Ball128 &z) {
  const int64_t e = common(x, y, bits);
  Wide a, b, r, s;
  if (!move(x, e, a, r) || !move(y, e, b, s)) {
    return false;
  }
  const __int128 m = x.neg ? -(__int128)a : (__int128)a, n = y.neg ? -(__int128)b : (__int128)b;
  const __int128 lo = std::min(m - (__int128)r, n - (__int128)s), hi = std::min(m + (__int128)r, n + (__int128)s), both = lo + hi;
  return rounded(both < 0 ? -(Wide)both : (Wide)both, both < 0, (Wide)(hi - lo), e - 1, bits, z);
}
inline bool larger(Ball128 x, Ball128 y, int64_t bits, Ball128 &z) {
  x.neg = !x.neg && x.m;
  y.neg = !y.neg && y.m;
  if (!smaller(x, y, bits, z)) {
    return false;
  }
  z.neg = !z.neg && z.m;
  return true;
}

inline bool multiply(const Ball128 &x, const Ball128 &y, int64_t bits, Ball128 &z) {
  const Long r = plus(plus(product(x.m, y.r), product(y.m, x.r)), Long{0, (Wide)x.r * y.r});
  return rounded(product(x.m, y.m), x.neg != y.neg, r, x.e + y.e, bits, z);
}

// One digit of a division: a / d with a below d * 2^64 and d with its highest bit set
inline uint64_t digit(Wide &a, uint64_t next, Wide d) {
  const uint64_t d1 = (uint64_t)(d >> 64), d0 = (uint64_t)d;
  const uint64_t a1 = (uint64_t)(a >> 64);
  uint64_t q;
  Wide left;
  bool more = true;
  if (a1 >= d1) { // equal
    q = ~(uint64_t)0;
    left = (Wide)(uint64_t)a + d1;
    more = !(left >> 64);
  } else {
    q = (uint64_t)(a / d1);
    left = a - (Wide)q * d1;
  }
  while (more && (Wide)q * d0 > (left << 64 | next)) { // twice at most
    --q;
    left += d1;
    more = !(left >> 64);
  }
  a = (a << 64 | next) - q * d; // below d, so what is lost above 2^128 does not count
  return q;
}
// a / d. False if that has more than 128 bits or the numbers are too long. rest: something is left
inline bool divide(Long a, Wide d, Wide &q, bool &rest) {
  const int s = 128 - length(d);
  if (length(a) + s > 256) {
    return false;
  }
  d <<= s;
  a = shiftedLeft(a, s);
  if (a.hi >= d) {
    return false;
  }
  Wide left = a.hi;
  const uint64_t high = left ? digit(left, (uint64_t)(a.lo >> 64), d) : 0;
  if (!a.hi) {
    left = a.lo >> 64;
  }
  q = (Wide)high << 64 | digit(left, (uint64_t)a.lo, d);
  rest = left != 0;
  return true;
}

inline int64_t goodBits(const Ball128 &b, int64_t bits) { return b.r ? std::min<int64_t>(bits, length(b.m) - length((Wide)b.r) + 34) : bits; }
inline bool divide(const Ball128 &x, const Ball128 &y, int64_t bits, Ball128 &z) {
  if (y.m <= y.r) { // 0 may be in it
    return false;
  }
  const int64_t k = std::max<int64_t>(0, std::min(goodBits(x, bits), goodBits(y, bits)) + length(y.m) - length(x.m) + 2);
  Wide m, r = 0;
  bool rest, over = false;
  if (length(x.m) + k > 255 || !divide(shiftedLeft({0, x.m}, k), y.m, m, rest)) {
    return false;
  }
  // (x.m y.r + y.m x.r) 2^k / (y.m (y.m - y.r)), rounded up. One division after the other gives the same
  if (y.r) {
    // x.m y.r 2^k / y.m is y.r times the quotient m and what is left of it, below y.m, over y.m. So for x.r = 0: y.r m / (y.m - y.r)
    // and a little more. With x.r 2^k / 1 added this may take 256 bits
    const Wide d = y.m - y.r;
    const Wide left = shiftedLeft({0, x.m}, k).lo - m * y.m; // below y.m, so the lower half says all
    const Long part = product(left, y.r);
    Wide more = 0;
    if (!divide(part, y.m, more, over)) {
      return false;
    }
    if (length((Wide)x.r) + k > 250) {
      return false;
    }
    Long t = plus(product(m, y.r), shiftedLeft({0, x.r}, k));
    t = plus(t, Long{0, more + over});
    if (!divide(t, d, r, over)) {
      return false;
    }
    r += over;
  } else if (x.r) {
    if (length((Wide)x.r) + k > 250 || !divide(shiftedLeft({0, x.r}, k), y.m, r, over)) {
      return false;
    }
    r += over;
  }
  return length(r) < 127 && rounded(m, x.neg != y.neg && m, r + rest, x.e - y.e - k, bits, z);
}

// n / d in lowest terms, d > 1, as ballOfFraction
inline Ball128 whole(int64_t n) { return {n < 0 ? 0 - (uint64_t)n : (uint64_t)n, 0, 0, n < 0}; }
inline bool fraction(int64_t n, int64_t d, int64_t bits, Ball128 &z) {
  const Ball128 x = whole(n);
  if (d >> 32 || length(x.m) > 64) {
    return divide(x, whole(d), bits, z);
  }
  if (n > 0 && !(n >> 31) && !(d >> 31) && (d & (d - 1)) && bits >= 64) { // as in ball64.h: the first digits, cut off, and an error of 2
    int k = length((uint64_t)d) - length((uint64_t)n) + 31;
    k += (uint64_t)n << k < (uint64_t)d << 31;
    const uint64_t a = (uint64_t)n << k;
    Wide q = a / (uint64_t)d;
    uint64_t left = a - (uint64_t)q * (uint64_t)d;
    for (int64_t i = bits - 32; i > 0; i -= 32) {
      const int s = (int)std::min<int64_t>(i, 32);
      const uint64_t up = left << s, p = up / (uint64_t)d;
      q = q << s | p;
      left = up - p * (uint64_t)d;
    }
    z = {q, 2, 32 - bits - k, false};
    return true;
  }
  const int64_t k = std::max<int64_t>(0, bits + length((uint64_t)d) - length(x.m) + 2);
  Wide q = (uint64_t)x.m / (uint64_t)d;
  uint64_t left = (uint64_t)x.m % (uint64_t)d;
  for (int64_t i = k; i > 0;) { // the quotient has no more than bits + 3 bits in the end
    const int s = (int)std::min<int64_t>(i, 32);
    q = (q << s) + (left << s) / (uint64_t)d;
    left = (left << s) % (uint64_t)d;
    i -= s;
  }
  return rounded(q, x.neg && q, left != 0, -k, bits, z);
}

// sqrt. Nothing if 0 may be inside, except for 0 itself
inline bool root(const Ball128 &x, int64_t bits, Ball128 &z) {
  if (isZero(x)) {
    z = {};
    return true;
  }
  if (x.neg || x.m <= x.r) {
    return false;
  }
  const int64_t k = 2 * std::max<int64_t>(0, bits - length(x.m) / 2 + 2) + (x.e & 1);
  const Long a = shiftedLeft({0, x.m}, k); // no more than 246 bits
  // The first s, from the processor, has about 50 right bits, and each step of Newton twice as many. Those of a - s^2 count
  const int even = k & 1;
  const double first = std::ldexp(std::sqrt(std::ldexp((double)x.m, even)), (int)((k - even) / 2));
  Wide s = (Wide)first;
  for (int i = 0; i < 4; ++i) {
    const Long square = product(s, s);
    const bool over = less(a, square);
    const Long d = over ? minus(square, a) : minus(a, square);
    if (!over && !d.hi && d.lo <= 2 * s) {
      break;
    }
    const Wide step = (Wide)((std::ldexp((double)d.hi, 128) + (double)d.lo) / (2 * (double)s));
    s = over ? s - step - 1 : s + step;
  }
  Long square = product(s, s);
  for (int i = 0; less(a, square); ++i) {
    if (i == 64) {
      return false;
    }
    --s;
    square = product(s, s);
  }
  Long left = minus(a, square);
  for (int i = 0; left.hi || left.lo > 2 * s; ++i) {
    if (i == 64) {
      return false;
    }
    left = minus(left, {0, 2 * s + 1});
    ++s;
  }
  Wide r = 0;
  if (x.r) {
    bool over;
    if (length((Wide)x.r) + k > 250 || !divide(shiftedLeft({0, x.r}, k), s, r, over)) {
      return false;
    }
    r += over;
  }
  return length(r) < 127 && rounded(s, false, r + (left.lo != 0), (x.e - k) / 2, bits, z);
}

} // namespace ball128
