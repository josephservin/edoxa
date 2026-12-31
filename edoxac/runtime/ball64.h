// Balls of machine numbers: what the operations of bigint.cc give with 64 bits, to the last bit, if it fits into the words; else nothing,
// and nothing either where they stop the run or report an error. So what is proved of them in proofs/EdoxaProofs/Ball.lean holds here too.
// tests/first_balls_test.edoxa compares. For the first ball of a node, see nodes.cc.
#pragma once

#include <algorithm>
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

inline bool add(Ball64 x, Ball64 y, bool minus, Ball64 &z) {
  y.neg = y.neg != minus && y.m;
  const bool noX = !x.m && !x.r, noY = !y.m && !y.r;
  const int64_t e = noX   ? y.e
                    : noY ? x.e
                          : std::max<int64_t>(std::min(x.e, y.e), std::max((int64_t)x.e + length(x.m), (int64_t)y.e + length(y.m)) - 66);
  // To the exponent e: to the left by 66 places at most, and then m has no more than 66
  auto moved = [e](const Ball64 &b, Wide &m, Wide &r) {
    int64_t k = b.e - e;
    if (!b.m && !b.r) {
      m = r = 0;
    } else if (k >= 0) {
      m = (Wide)b.m << k;
      r = (Wide)b.r << k;
    } else {
      m = shiftDown(b.m, b.neg, -k);
      r = shiftUp(b.r, -k) + 1;
    }
  };
  Wide a, b, r, s;
  moved(x, a, r);
  moved(y, b, s);
  const bool same = x.neg == y.neg;
  return rounded(same ? a + b : a > b ? a - b : b - a, same || a > b ? x.neg : y.neg, r + s, e, z);
}

inline bool multiply(const Ball64 &x, const Ball64 &y, Ball64 &z) {
  return rounded((Wide)x.m * y.m, x.neg != y.neg, (Wide)x.m * y.r + (Wide)y.m * x.r + (Wide)x.r * y.r, (int64_t)x.e + y.e, z);
}

inline bool divide(const Ball64 &x, const Ball64 &y, Ball64 &z) {
  if (y.m <= y.r) { // 0 may be in it
    return false;
  }
  const int64_t k = 66 + length(y.m) - length(x.m);
  Wide m, r = 0;
  bool rest, over;
  if (!divide(x.m, k, y.m, m, rest)) {
    return false;
  }
  // (x.m y.r + y.m x.r) 2^k / (y.m (y.m - y.r)), rounded up. One division after the other gives the same
  if (!y.r) {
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
  return divide(x, {(uint64_t)d, 0, 0, false}, z);
}

} // namespace ball64
