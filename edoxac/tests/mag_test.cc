// runtime/mag.h against GMP, on random numbers and on those with long runs of 0 and 1, which find missing carries. Not part of
// "make test", since it needs GMP:
//   c++ -std=c++20 -O2 -Iruntime tests/mag_test.cc -lgmp -o mag_test && ./mag_test [seconds] [seed]
// Once more with -DEDOXA_PLAIN_LIMBS, for the loops in C++ that processors without fast loops use; and
// with g++ as well as clang++, for they treat __asm__ differently.
#include "mag.h"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <gmp.h>
#include <random>

using namespace mag;
static std::mt19937_64 rnd;
static size_t below(size_t n) { return rnd() % n; }

static Mag number(size_t most) { // up to so many limbs
  Mag a(below(most + 1));
  int how = (int)below(4);
  for (auto &x : a) {
    x = how == 0 ? rnd() : how == 1 ? 0 - (Limb)below(2) : how == 2 ? (below(8) ? ~(Limb)0 : rnd()) : (below(8) ? 0 : (Limb)1 << below(64));
  }
  trim(a);
  return a;
}
struct Z {
  mpz_t z;
  Z() { mpz_init(z); }
  Z(const Mag &a) : Z() { mpz_import(z, a.size(), -1, 8, 0, 0, a.data()); }
  ~Z() { mpz_clear(z); }
};
static void check(const char *what, const Mag &a, const Z &z) {
  if (mpz_cmp(Z(a).z, z.z) || (!a.empty() && !a.back())) {
    printf("wrong: %s\n", what);
    exit(1);
  }
}

// Division by Newton's method, by itself: also for lengths at which divMag does not use it
template <class C> static void newton(const char *what, const Mag &a, Mag b, size_t k) {
  size_t n = b.size(), m = a.size() - n + 1;
  size_t s = (size_t)__builtin_clzll(b.back());
  b = shiftLeft(b, s);
  Mag u = shiftLeft(a, s), q(m);
  u.resize(n + m);
  Z x(u), y(b), z, w;
  std::vector<Limb> i = inverseNewton<C>(b.data() + n - k, k);
  Mag d(b.begin() + (ptrdiff_t)(n - k), b.end()), one(2 * k + 1), p = mulMag(d, Mag(i.data(), i.data() + i.size()));
  one.back() = 1;
  p = cmpMag(p, one) < 0 ? subMag(one, p) : subMag(p, one);
  if (p.size() > k + 1 || (p.size() == k + 1 && p.back() > 1)) { // 2 B^k and more
    printf("wrong: inverse, %s\n", what);
    exit(1);
  }
  divNewton<C>(q.data(), u.data(), b.data(), n, m, k);
  trim(q);
  trim(u);
  mpz_tdiv_qr(z.z, w.z, x.z, y.z);
  check(what, q, z);
  check(what, u, w);
}

int main(int c, char **v) {
  double seconds = c > 1 ? atof(v[1]) : 10;
  rnd.seed(c > 2 ? strtoull(v[2], nullptr, 10) : 1);
  auto start = std::chrono::steady_clock::now();
  size_t runs = 0;
  for (; std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() < seconds; ++runs) {
    size_t sizes[] = {3, 40, 150, 700, 3000}; // schoolbook, Karatsuba, Toom-Cook 3; the transform, which comes later, has its own check
    size_t size = sizes[below(runs % 8 ? 4 : 5)];
    Mag a = number(size), b = number(below(2) ? size : size / 3 + 1), q, r;
    if (!below(3)) { // of similar lengths
      b = number(3);
      b.resize(a.size() - std::min(a.size(), below(a.size() / 3 + 1)));
      for (auto &x : b) {
        x = below(2) ? rnd() : 0 - (Limb)below(2);
      }
      trim(b);
    }
    if (!below(3) && !b.empty()) { // near a multiple of b
      a = mulMag(b, number(size));
      a = below(2) || a.empty() ? addMag(a, {1}) : subMag(a, {1});
    }
    Z x(a), y(b), z, w;
    size_t k = below(64 * size + 1);
    check("add", addMag(a, b), (mpz_add(z.z, x.z, y.z), z));
    check("mul", mulMag(a, b), (mpz_mul(z.z, x.z, y.z), z));
    check("square", mulMag(a, a), (mpz_mul(z.z, x.z, x.z), z));
    if (!a.empty() && !b.empty()) {
      Mag p(a.size() + b.size());
      transform::product(p.data(), a.data(), a.size(), b.data(), b.size());
      trim(p);
      check("transform", p, (mpz_mul(z.z, x.z, y.z), z));
#ifdef EDOXA_FP_TRANSFORM
      p.resize(a.size() + b.size());
      transform_fp::product(p.data(), a.data(), a.size(), b.data(), b.size());
      trim(p);
      check("transform with doubles", p, z);
      p.resize(2 * a.size());
      transform_fp::product(p.data(), a.data(), a.size(), a.data(), a.size());
      trim(p);
      check("square by it", p, (mpz_mul(z.z, x.z, x.z), z));
#endif
    }
    if (cmpMag(a, b) >= 0) {
      check("sub", subMag(a, b), (mpz_sub(z.z, x.z, y.z), z));
    }
    check("shift left", shiftLeft(a, k), (mpz_mul_2exp(z.z, x.z, k), z));
    check("shift right", shiftRight(a, k), (mpz_fdiv_q_2exp(z.z, x.z, k), z));
    check("lowest", lowest(a, k), (mpz_fdiv_r_2exp(z.z, x.z, k), z));
    if (anyBelow(a, k) != (mpz_sgn(z.z) != 0)) {
      printf("wrong: anyBelow\n");
      return 1;
    }
    if (!a.empty()) { // by one limb; also in place
      Limb l = below(2) ? rnd() : ~(Limb)0 << below(64);
      Mag p(a.size() + 1), o = a;
      p[a.size()] = mulN(p.data(), a.data(), a.size(), l);
      Limb top = mulN(o.data(), o.data(), o.size(), l);
      o.push_back(top);
      trim(p);
      trim(o);
      check("by a limb", p, (mpz_mul(z.z, x.z, Z(ofLimb(l)).z), z));
      check("by a limb, in place", o, z);
    }
    if (b.size() > 1) { // a quotient of about one limb
      Limb one = below(3) ? (below(2) ? below(9) : rnd() >> below(64)) : 0 - (Limb)below(3);
      Mag u = below(8) ? mulMag(b, ofLimb(one)) : a, rest(b.size());
      u = below(3) ? addMag(u, lowest(a, below(bitsOf(b)))) : below(2) || u.empty() ? u : subMag(u, {1});
      Limb l;
      bool may = u.size() == b.size() || u.size() == b.size() + 1;
      if (may) {
        Z v(u);
        mpz_tdiv_qr(z.z, w.z, v.z, y.z);
        if (divToLimb(rest.data(), u.data(), u.size(), b.data(), b.size(), l)) {
          trim(rest);
          check("quotient of a limb", ofLimb(l), z);
          check("rest with a quotient of a limb", rest, w);
        } else if (mpz_sizeinbase(z.z, 2) < 63) {
          printf("wrong: a small quotient is refused\n");
          return 1;
        }
      }
    }
    if (!b.empty()) {
      divMag(a, b, q, r);
      mpz_tdiv_qr(z.z, w.z, x.z, y.z);
      check("quotient", q, z);
      check("rest", r, w);
      if (a.size() >= b.size()) {
        size_t most = std::min(b.size(), a.size() - b.size() + 1), k = std::max<size_t>(most / (1 + below(4)), 1);
        newton<transform::Cyclic>("division by Newton's method", a, b, k);
#ifdef EDOXA_FP_TRANSFORM
        newton<transform_fp::Cyclic>("division by Newton's method, with doubles", a, b, k);
#endif
      }
      q = a;
      check("small rest", ofLimb(divSmall(q, b[0] | 1)), (mpz_set(w.z, Z(Mag{b[0] | 1}).z), mpz_tdiv_qr(z.z, w.z, x.z, w.z), w));
      check("small quotient", q, z);
    }
    check("gcd", gcdMag(a, b), (mpz_gcd(z.z, x.z, y.z), z));
    q = mulMag(number(20), Mag{below(9) + 1}); // with a common factor
    check("gcd with a factor", gcdMag(mulMag(a, q), mulMag(b, q)), (mpz_mul(z.z, x.z, Z(q).z), mpz_mul(w.z, y.z, Z(q).z), mpz_gcd(z.z, z.z, w.z), z));
    if (!below(3)) { // near a square
      a = mulMag(a, a);
      a = below(2) || a.empty() ? a : subMag(a, {1});
    }
    Mag s = sqrtMag(a, r);
    mpz_sqrtrem(z.z, w.z, Z(a).z);
    check("root", s, z);
    check("rest of the root", r, w);
  }
  printf("%zu rounds, no difference to GMP\n", runs);
}
