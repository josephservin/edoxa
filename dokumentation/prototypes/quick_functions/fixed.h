// Prototype: exp, sin and cos in fixed point with n limbs behind the point, 5 to 72, called fixed.h in the design in PLAN.md.
// Not for use: the buffers are static, so for one thread only. Levels, ShortUpTo, Fewer and Root choose between the variants that were measured.
#pragma once
namespace mid {
using mag::Limb; using mag::Wide;
constexpr size_t Most = 72;
extern Limb ExpT[3][32][Most], SinT[3][32][Most], CosT[3][32][Most], Log2T[Most + 2], QuarterT[Most + 2]; // the lowest limb first
inline int Levels = 3; inline size_t ShortUpTo = 0; inline double Stretch = 1; inline bool Fewer = true, Root = false;

// r = a * b / 2^(64 n), too small by less than n + 1
inline void high(Limb *r, const Limb *a, const Limb *b, size_t n) {
  Limb w[2 * Most + 2];
  if (n <= ShortUpTo) { // the products of limbs i, j with i + j >= n - 1
    w[n] = 0; w[n - 1] = 0;
    { Wide q = (Wide)a[n - 1] * b[0]; w[n - 1] = (Limb)q; w[n] = (Limb)(q >> 64); }
    for (size_t i = 1; i < n; ++i) { // b[i] * a[n-1-i .. n-1] at n-1 ..
      w[n + i] = mag::addMul(w + n - 1, a + n - 1 - i, i + 1, b[i]);
    }
    std::copy(w + n, w + 2 * n, r);
    return;
  }
  static Limb t[6 * Most + 400];
  mag::mulN(w, a, b, n, t);
  std::copy(w + n, w + 2 * n, r);
}
inline Limb divSmall(Limb *a, size_t n, Limb d) { return mag::divByLimb(a, a, n, d); }

// The sums of u^k / f(k), k < N: f(k) = k!, or for y = u^2 (2k+1)! or (2k)! with alternating signs. a / c is the sum so far, from the last term on, and c
// takes up the factors as long as it fits into a limb. Of a term that is multiplied by a high power of y later, the lower limbs are left out (Fewer)
struct Powers { Limb p[20][Most]; size_t m; };
inline size_t rootOf(size_t N) { size_t m = 1; while (m * m < N * Stretch) ++m; return m; }
inline void powers(Powers &P, const Limb *y, size_t n, size_t m) {
  P.m = m;
  std::copy(y, y + n, P.p[1]);
  for (size_t i = 2; i <= m; ++i) high(P.p[i], P.p[i / 2], P.p[i - i / 2], n);
}
enum Kind { Plain, Odd, Even };
inline Limb factorOf(Kind f, size_t k) { return f == Plain ? k : f == Odd ? 2 * k * (2 * k + 1) : 2 * k * (2 * k - 1); } // f(k) / f(k-1)
// bits: y < 2^-bits
inline void series(Limb *a, const Powers &P, Kind f, size_t N, size_t n, int bits) {
  const size_t m = P.m;
  std::fill(a, a + n + 1, 0);
  const bool alt = f != Plain;
  Limb c = 1;
  size_t low = 0; // limbs left out below
  bool negA = false; // sign of a
  for (size_t k = N; k-- > 0;) {
    const size_t i = k % m, j = k / m;
    low = Fewer ? std::min(n - 2, (size_t)((j * m) * (size_t)bits / 64)) : 0;
    const size_t l = n - low;
    const bool minus = alt && (k & 1);
    // a += (+-) c * y^i
    if (minus == negA) {
      if (i) a[n] += mag::addMul(a + low, P.p[i] + low, l, c); else a[n] += c;
    } else {
      Limb borrow;
      if (i) { borrow = mag::subMul(a + low, P.p[i] + low, l, c); bool under = a[n] < borrow; a[n] -= borrow; borrow = under; }
      else { borrow = a[n] < c; a[n] -= c; }
      if (borrow) { Limb cc = 1; for (size_t q = low; q <= n; ++q) { a[q] = ~a[q] + cc; cc = cc && !a[q]; } negA = !negA; }
    }
    if (k == 0) break;
    const Limb g = factorOf(f, k);
    Limb next;
    if (__builtin_mul_overflow(c, g, &next) || next >> 62) {
      divSmall(a + low, l + 1, c);
      next = g;
      // now a is over 1/f(k)
    }
    c = next;
    if (i == 0) { // times y^m, with the limbs of now
      const size_t low = Fewer ? std::min(n - 2, (j - 1) * m * (size_t)bits / 64) : 0, l = n - low;
      Limb top = a[n], r[Most + 1];
      high(r + low, a + low, P.p[m] + low, l);
      r[n] = top ? mag::addMul(r + low, P.p[m] + low, l, top) : 0;
      std::copy(r + low, r + n + 1, a + low);
    }
  }
  divSmall(a, n + 1, c); // c = 1 or f(k)/f(0)
}
inline size_t terms(Kind f, int bits, size_t w) { // y^N / f(N) < 2^-w
  size_t l = 0;
  for (size_t k = 1;; ++k) { l += 63 - __builtin_clzll(factorOf(f, k)); if (k * bits + l >= w) return k; }
}

// a = e^t / 4 for t = T / 2^(64n) < 23/32
inline void expPart(Limb *z, const Limb *T, size_t n) {
  Limb u[Most], a[Most + 1], e[Most];
  std::copy(T, T + n, u);
  const Limb top = T[n - 1];
  const int bits = 5 * Levels;
  u[n - 1] &= ~(Limb)0 >> bits;
  static Powers P;
  const size_t N = terms(Plain, bits, 64 * n - 8), m = std::min<size_t>(19, std::max<size_t>(2, rootOf(N)));
  powers(P, u, n, m);
  series(a, P, Plain, N, n, bits); // 1 + u + ...
  const auto tab = [&](int l) { return ExpT[l][top >> (59 - 5 * l) & 31] + (Most - n); };
  std::copy(tab(0), tab(0) + n, e);
  for (int l = 1; l < Levels; ++l) { high(e, e, tab(l), n); }
  high(z, e, a, n);
  if (a[n]) mag::addN(z, z, e, n); // tables are e^t / 2
}
// s = sin t / 2... tables sin, cos as numbers / 2^(64n), cos 0 = 1 - ulp
inline void trigPart(Limb *s, Limb *c, const Limb *T, size_t n) {
  Limb u[Most], v[Most], a[Most + 1], b[Most + 1], su[Most], cu[Most];
  std::copy(T, T + n, u);
  const Limb top = T[n - 1];
  const int bits = 5 * Levels;
  u[n - 1] &= ~(Limb)0 >> bits;
  high(v, u, u, n);
  static Powers P;
  const size_t N = terms(Odd, 2 * bits, 64 * n - 8), m = std::min<size_t>(19, std::max<size_t>(2, rootOf(Root ? N : 2 * N)));
  powers(P, v, n, m);
  series(a, P, Odd, N, n, 2 * bits);
  if (a[n]) std::copy(u, u + n, su); else high(su, u, a, n);
  if (Root) { // cos u = sqrt (1 - s^2)
    mag::Mag q(2 * n), rest;
    high(v, su, su, n);
    bool zero = true;
    for (size_t i = 0; i < n; ++i) { q[n + i] = ~v[i]; zero = zero && !v[i]; }
    mag::Mag root = mag::sqrtMag(q, rest);
    std::copy(root.data(), root.data() + n, cu);
  } else {
    series(b, P, Even, N + 1, n, 2 * bits);
    if (b[n]) std::fill(cu, cu + n, ~(Limb)0); else std::copy(b, b + n, cu);
  }
  Limb S[Most], C[Most], x[Most], y[Most], z[Most];
  const Limb *ls = SinT[0][top >> 59] + Most - n, *lc = CosT[0][top >> 59] + Most - n;
  std::copy(ls, ls + n, S); std::copy(lc, lc + n, C);
  for (int l = 1; l <= Levels; ++l) {
    const Limb *s2 = l < Levels ? SinT[l][top >> (59 - 5 * l) & 31] + Most - n : su, *c2 = l < Levels ? CosT[l][top >> (59 - 5 * l) & 31] + Most - n : cu;
    high(x, S, c2, n); high(y, C, s2, n); high(z, S, s2, n);
    mag::addN(S, x, y, n);
    high(x, C, c2, n); mag::subN(C, x, z, n);
  }
  std::copy(S, S + n, s); std::copy(C, C + n, c);
}
}
