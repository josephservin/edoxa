#pragma once
// exp, sin and cos for 245 to 4,500 bits (some 70 to 1,300 places), and for fewer if the argument is too long for quick256.h: the steps of quick256.h with n limbs behind the point, n = 4 to 72.
// proofs/EdoxaProofs/Fixed.lean and FixedTrig.lean prove it for the same steps, and proofs/check.sh compares the balls: change both together.
#include "mag.h"
#include "fixed_tables.h"

#include <algorithm>
#include <cstdint>

namespace fixed {

using mag::Limb;
using mag::Wide;
constexpr size_t MostLimbs = 72, MostPowers = 19;
constexpr int64_t MostBits = 4500;
constexpr int Bits = 15; // the three tables take so many bits of the argument
static_assert(sizeof Exp32[0] == MostLimbs * sizeof(Limb), "the tables have as many limbs as the longest numbers");

// So many limbs for p bits: at least 24 more, for the errors
inline size_t limbsFor(int64_t p) { return std::max<size_t>(4, (size_t)(p + 87) / 64); }

// What does not fit into machine words otherwise. It stands on the stack of the process: 25 kB
struct Room {
  Limb powers[MostPowers + 1][MostLimbs], wide[2 * MostLimbs + 2], work[6 * MostLimbs + 400];
};

// r = a * b / 2^(64 n), cut off. r may be a or b
inline void high(Limb *r, const Limb *a, const Limb *b, size_t n, Room &room) {
  mag::mulN(room.wide, a, b, n, room.work);
  std::copy(room.wide + n, room.wide + 2 * n, r);
}
// The same for an a of n + 1 limbs, and so has r
inline void highLong(Limb *r, const Limb *a, const Limb *b, size_t n, Room &room) {
  const Limb top = a[n];
  high(r, a, b, n, room);
  r[n] = top ? mag::addMul(r, b, n, top) : 0;
}

// So many terms are needed for w bits behind the point, if y < 2^-q; the k-th is y / factor(k) times the one before
template <class F> size_t terms(F factor, int64_t q, int64_t w) {
  int64_t l = 0;
  for (size_t k = 1;; ++k) {
    l += 63 - __builtin_clzll(factor(k));
    if (q * (int64_t)k + l >= w) {
      return k;
    }
  }
}

// How many powers of y a series of N terms is computed with: about the root of N
inline size_t groups(size_t N) {
  size_t m = 2;
  while (m * m < N && m < MostPowers) {
    ++m;
  }
  return m;
}
// y, y^2, ..., y^m
inline void powers(const Limb *y, size_t m, size_t n, Room &room) {
  std::copy(y, y + n, room.powers[1]);
  for (size_t i = 2; i <= m; ++i) {
    high(room.powers[i], room.powers[i - 1], room.powers[1], n, room);
  }
}
// a / 2^(64 n) = 1 + y / f(1) + ... + y^(N-1) / (f(1) ... f(N-1)) for y < 2^-q, or with alternating signs; a has n + 1 limbs. As M. S. Paterson and
// L. J. Stockmeyer, On the number of nonscalar multiplications necessary to evaluate polynomials (1973): the powers of y up to the m-th, which are
// in the room, and Horner's scheme in y^m. a / c is the sum from the k-th term on, divided by y^(m j) and by the last factors: c takes up the
// factors as long as they fit. What is multiplied by y^(m j) later needs only its upper limbs: low are left out
template <class F> void series(Limb *a, F factor, bool alternating, int64_t q, size_t N, size_t m, size_t n, Room &room) {
  const auto lowFor = [&](size_t j) { return std::min(n - 2, j * m * (size_t)q / 64); };
  std::fill(a, a + n + 1, 0);
  Limb c = 1;
  bool below = false; // is a a number below 0?
  for (size_t k = N - 1;; --k) {
    const size_t i = k % m, j = k / m, low = lowFor(j);
    const bool minus = alternating && (k & 1);
    if (minus == below) {
      a[n] += i ? mag::addMul(a + low, room.powers[i] + low, n - low, c) : c;
    } else {
      const Limb over = i ? mag::subMul(a + low, room.powers[i] + low, n - low, c) : c;
      const bool under = a[n] < over;
      a[n] -= over;
      if (under) {
        Limb one = 1;
        for (size_t l = low; l <= n; ++l) {
          a[l] = ~a[l] + one;
          one = one && !a[l];
        }
        below = !below;
      }
    }
    if (!k) {
      break;
    }
    const Limb f = factor(k);
    if ((Wide)c * f >> 62) {
      mag::divByLimb(a + low, a + low, n - low + 1, c);
      c = f;
    } else {
      c *= f;
    }
    if (!i) {
      const size_t next = lowFor(j - 1);
      highLong(a + next, a + next, room.powers[m] + next, n - next, room);
    }
  }
  mag::divByLimb(a, a, n + 1, c);
}

// z = e^t * 2^(64 n - 3) for t = T / 2^(64 n) < 23/32. With what the reduction by log 2 adds, the error is below Error
constexpr uint64_t Error = 64;
inline void expPart(Limb *z, const Limb *T, size_t n, Room &room) {
  const Limb top = T[n - 1];
  Limb u[MostLimbs], a[MostLimbs + 1], e[MostLimbs];
  std::copy(T, T + n, u);
  u[n - 1] &= ~(Limb)0 >> Bits;
  const auto factor = [](size_t k) { return (Limb)k; };
  const size_t N = terms(factor, Bits, 64 * (int64_t)n);
  const size_t m = groups(N);
  powers(u, m, n, room);
  series(a, factor, false, Bits, N, m, n, room);
  const size_t skip = MostLimbs - n;
  high(e, Exp32[top >> 59] + skip, Exp1024[top >> 54 & 31] + skip, n, room);
  high(e, e, Exp32768[top >> 49 & 31] + skip, n, room);
  highLong(a, a, e, n, room);
  std::copy(a, a + n, z);
}

// c * k / 2^64 for c = 0.c of n + 1 limbs, the upper ones of a table: n limbs, and what is above goes into top
inline void times(Limb *z, const Limb *c, Limb k, size_t n, Limb &top) {
  Limb w[MostLimbs + 1];
  top = mag::mulN(w, c + MostLimbs - n, n + 1, k);
  std::copy(w + 1, w + n + 1, z);
}

// e^x = z * 2^(k + 3 - 64 n), wrong by less than Error units, for x = +- F / 2^(64 n), F with n + 1 limbs and below 2^20. False if x is not for this: one next to a multiple of log 2, with neg
inline bool exp(const Limb *F, bool neg, size_t n, Limb *z, int64_t &k) {
  Limb t[MostLimbs], M;
  // q is x / log 2, sometimes too small by 1: then the rest is a little more than log 2, for which the tables have room. Not so for -x: false then
  const Limb q = (Limb)((Wide)(F[n] << 40 | F[n - 1] >> 24) * 0xb8aa3b295c17f0bb >> 103);
  times(t, Log2, q, n, M);
  M += mag::subN(t, F, t, n);
  if (F[n] != M) {
    return false;
  }
  k = (int64_t)q;
  if (neg) {
    if (mag::subN(t, Log2 + MostLimbs + 1 - n, t, n)) {
      return false;
    }
    k = -k - 1;
  }
  if (t[n - 1] >> 59 >= 23) {
    return false;
  }
  Room room;
  expPart(z, t, n, room);
  return true;
}

// Sine and cosine of a + b, for tables of twice the size: four products, each cut off
inline void turn(Limb *s, Limb *c, const Limb *s2, const Limb *c2, size_t n, Room &room) {
  Limb x[MostLimbs], y[MostLimbs];
  high(x, s, s2, n, room);
  high(y, c, s2, n, room);
  high(s, s, c2, n, room);
  mag::addN(s, s, y, n);
  high(c, c, c2, n, room);
  mag::subN(c, c, x, n);
}

// s = sin t * 2^(64 n - 3) and c = cos t * 2^(64 n - 3) for t = T / 2^(64 n) < 26/32, with an error below Error, also after the reduction.
// With t = i/32 + j/1024 + l/32768 + u: the series for sin u / u in v = u^2 < 2^-30, and the one for d = sin (u/2) / (u/2) in v / 4, which has the same
// powers and four times the factors; 1 - cos u = 2 sin^2 (u/2) = v d^2 / 2
inline void trigPart(Limb *s, Limb *c, const Limb *T, size_t n, Room &room) {
  const Limb top = T[n - 1];
  Limb u[MostLimbs], v[MostLimbs], a[MostLimbs + 1], b[MostLimbs + 1], d[MostLimbs + 1], x[MostLimbs], y[MostLimbs];
  std::copy(T, T + n, u);
  u[n - 1] &= ~(Limb)0 >> Bits;
  high(v, u, u, n, room);
  const auto whole = [](size_t k) { return (Limb)(2 * k) * (2 * k + 1); };
  const auto half = [](size_t k) { return (Limb)(8 * k) * (2 * k + 1); };
  const size_t N = terms(whole, 2 * Bits, 64 * (int64_t)n), m = groups(2 * N);
  powers(v, m, n, room);
  series(a, whole, true, 2 * Bits, N, m, n, room);
  series(d, half, true, 2 * Bits, terms(half, 2 * Bits, 64 * (int64_t)n), m, n, room);
  highLong(a, a, u, n, room); // sin u
  highLong(b, d, v, n, room);
  highLong(b, d, b, n, room);
  mag::divByLimb(b, b, n, 2); // 1 - cos u
  const size_t skip = MostLimbs - n;
  std::copy(Sin32[top >> 59] + skip, Sin32[top >> 59] + MostLimbs, s);
  std::copy(Cos32[top >> 59] + skip, Cos32[top >> 59] + MostLimbs, c);
  turn(s, c, Sin1024[top >> 54 & 31] + skip, Cos1024[top >> 54 & 31] + skip, n, room);
  turn(s, c, Sin32768[top >> 49 & 31] + skip, Cos32768[top >> 49 & 31] + skip, n, room);
  high(x, s, a, n, room);
  high(y, c, a, n, room);
  high(a, s, b, n, room);
  high(b, c, b, n, room);
  mag::subN(s, s, a, n);
  mag::addN(s, s, y, n);
  mag::subN(c, c, b, n);
  mag::subN(c, c, x, n);
}

// sin x and cos x, 2^(64 n - 3) times and wrong by less than Error units, for x = +- F / 2^(64 n), F with n + 1 limbs and below 2^20. below and
// left tell whether they are negative. False if x is not for this
inline bool sinCos(const Limb *F, bool neg, size_t n, Limb *sine, bool &below, Limb *cosine, bool &left) {
  Limb t[MostLimbs], M;
  // the nearest number k of quarter turns, and what is left: at most a little more than pi / 4
  const Limb k = (Limb)(((Wide)(F[n] << 40 | F[n - 1] >> 24) * 0xa2f9836e4e441529 + ((Wide)1 << 103)) >> 104);
  times(t, Quarter, 2 * k, n, M);
  Limb rest = F[n] - M;
  bool under = F[n] < M;
  if (rest == 0) {
    size_t i = n;
    while (i-- > 0 && F[i] == t[i]) {
    }
    under = i < n && F[i] < t[i];
  }
  if (under) {
    rest = M - F[n] - mag::subN(t, t, F, n);
  } else {
    rest -= mag::subN(t, F, t, n);
  }
  if (rest || t[n - 1] >> 59 >= 26) { // never
    return false;
  }
  Room room;
  const bool turned = k & 1, half = k >> 1 & 1; // (s, c), (c, -s), (-s, -c), (-c, s)
  trigPart(turned ? cosine : sine, turned ? sine : cosine, t, n, room);
  below = ((!turned && under) != half) != neg;
  left = (turned && !under) != half;
  return true;
}

} // namespace fixed
