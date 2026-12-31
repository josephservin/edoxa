// Part of bigint.cc. The balls of a trial run (roundTrial, and trial in lib/precise_reals.edoxa) of nodes.cc. It asks only how the errors grow, so
// 64 bits of the number are kept, and the error is a floating-point number with an exponent of its own: in a long loop it is thousands of
// bits longer than the number, and as a whole number each operation would take as long as in the run that counts. Nothing is proven here:
// the result only says which number of bits to try next.

struct Trial {
  uint64_t m = 0; // the number is m * 2^e, or -m * 2^e
  int64_t e = 0;
  double r = 0; // the error r * 2^re, r in [1/2, 1), or 0 for none
  int64_t re = 0;
  bool neg = false;
};

namespace trial {

using ball64::length, ball64::Wide;

inline double timesPower(double x, int64_t k) { return k < -200 ? 0 : std::ldexp(x, (int)k); } // for k =< 200
// The error grows by x * 2^e, for x >= 0
inline void grow(Trial &z, double x, int64_t e) {
  if (x == 0) {
    return;
  }
  int k;
  if (z.r == 0) {
    z.r = std::frexp(x, &k);
    z.re = e + k;
    return;
  }
  x = std::frexp(x, &k);
  e += k;
  const int64_t top = std::max(e, z.re);
  z.r = std::frexp(timesPower(x, e - top) + timesPower(z.r, z.re - top), &k);
  z.re = top + k;
}
// m * 2^e as the number of z, whose error is there already
inline Trial finished(Wide m, bool neg, int64_t e, Trial z) {
  if (const int k = length(m) - 64; k > 0) {
    m >>= k;
    e += k;
    grow(z, 1, e);
  }
  z.m = (uint64_t)m;
  z.neg = neg && m;
  z.e = e;
  constexpr int64_t Most = 1 << 21; // as in roundTrial
  if (e > Most || e < -Most || (z.r != 0 && z.re - e > Most)) {
    tooFew();
  }
  return z;
}

inline Trial add(Trial x, Trial y, bool minus) {
  y.neg = y.neg != minus;
  if (!x.m || !y.m) { // one is only an error
    Trial z = x.m ? x : y;
    const Trial &o = x.m ? y : x;
    grow(z, o.r, o.re);
    return finished(z.m, z.neg, z.e, z);
  }
  // Digits far below the last one of the sum are cut off
  const int64_t e = std::max(std::min(x.e, y.e), std::max(x.e + length(x.m), y.e + length(y.m)) - 66);
  Trial z;
  z.r = x.r, z.re = x.re;
  grow(z, y.r, y.re);
  auto moved = [&](const Trial &a) {
    if (a.e >= e) {
      return (Wide)a.m << (a.e - e);
    }
    grow(z, 1, e);
    return e - a.e < 64 ? (Wide)(a.m >> (e - a.e)) : (Wide)0;
  };
  const Wide a = moved(x), b = moved(y);
  return x.neg == y.neg ? finished(a + b, x.neg, e, z) : a > b ? finished(a - b, x.neg, e, z) : finished(b - a, y.neg, e, z);
}
inline Trial multiply(const Trial &x, const Trial &y) { // the product of the errors is left out, as in mulBalls
  Trial z;
  grow(z, (double)x.m * y.r, x.e + y.re);
  grow(z, (double)y.m * x.r, y.e + x.re);
  return finished((Wide)x.m * y.m, x.neg != y.neg, x.e + y.e, z);
}
inline Trial divide(const Trial &x, const Trial &y) {
  if (!y.m) {
    tooFew();
  }
  // The dividend with 128 bits, so the quotient has 64 or more
  const int k = 64 + (x.m ? __builtin_clzll(x.m) : 0);
  const Wide n = (Wide)x.m << k;
  const int64_t e = x.e - k - y.e;
  Trial z;
  grow(z, x.r / (double)y.m, x.re - y.e);
  grow(z, (double)x.m / (double)y.m * y.r / (double)y.m, x.e + y.re - 2 * y.e);
  if (n % y.m) {
    grow(z, 1, e);
  }
  return finished(n / y.m, x.neg != y.neg, e, z);
}

// Between these and the words of a run. In place of the number of limbs of the error stands Float, and behind the number the error
constexpr uint64_t Float = ~(uint64_t)0;
constexpr size_t Words = 3;
inline Trial load(const BallArg &a) {
  Trial z;
  if (!a.words) {
    z.neg = a.whole < 0;
    z.m = z.neg ? 0 - (uint64_t)a.whole : (uint64_t)a.whole;
    return z;
  }
  const uint64_t *w = a.words, *m = w + RawHead;
  z.neg = w[2];
  if (w[4] == Float) {
    z.m = m[0];
    z.e = (int64_t)w[1];
    memcpy(&z.r, m + 1, 8);
    z.re = (int64_t)m[2];
    return z;
  }
  const size_t n = w[3], k = w[4];
  if (k) { // the two upper limbs are more than a double holds
    const uint64_t *r = m + n;
    grow(z, (double)r[k - 1], (int64_t)w[1] + 64 * (int64_t)(k - 1));
    if (k > 1) {
      grow(z, (double)r[k - 2], (int64_t)w[1] + 64 * (int64_t)(k - 2));
    }
  }
  if (n < 2) {
    return finished(n ? m[0] : 0, z.neg, (int64_t)w[1], z);
  }
  const bool more = std::any_of(m, m + n - 2, [](uint64_t x) { return x != 0; });
  if (more) {
    grow(z, 1, (int64_t)w[1] + 64 * (int64_t)(n - 2));
  }
  return finished((Wide)m[n - 1] << 64 | m[n - 2], z.neg, (int64_t)w[1] + 64 * (int64_t)(n - 2), z);
}
inline uint64_t *store(const Trial &z, uint64_t *room) {
  if (!room || room[0] < Words) {
    room = (uint64_t *)heapAlloc(H_DATA, (RawHead + Words) * sizeof(uint64_t));
    room[0] = Words;
  }
  room[1] = (uint64_t)z.e;
  room[2] = z.neg;
  room[3] = 1;
  room[4] = Float;
  room[RawHead] = z.m;
  memcpy(room + RawHead + 1, &z.r, 8);
  room[RawHead + 2] = (uint64_t)z.re;
  return room;
}
// For a node that the library computes, and at the end: with the error as a whole number
inline Ball whole(Trial z) {
  if (z.r != 0) { // a small error needs a small unit: 1 +- 2^-40 is not 1 +- 1
    const int up = z.m ? __builtin_clzll(z.m) : 0;
    z.m <<= up;
    z.e = z.m ? z.e - up : z.re - 32;
  }
  Ball b;
  b.m.m = ofLimb(z.m);
  b.m.neg = z.neg;
  b.e = z.e;
  if (z.r != 0) {
    const int64_t k = z.re - z.e - 53; // r is a whole number times 2^-53
    const Mag r = ofLimb((uint64_t)std::ldexp(z.r, 53));
    b.r = k >= 0 ? magnitudeShifted(r, k) : k > -64 ? addMag(shiftRight(r, (size_t)-k), {1}) : Mag{1};
  }
  return b;
}

} // namespace trial
