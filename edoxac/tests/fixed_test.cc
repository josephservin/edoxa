// runtime/fixed.h against Arb: e^x, sin x and cos x on random numbers, on numbers with long rows of ones or zeros, next to the borders of the tables and next to multiples of log 2 and pi/4.
// Not part of "make test", since it needs FLINT 3:
//   c++ -std=c++20 -O2 -Iruntime tests/fixed_test.cc -lflint -lgmp -o fixed_test && ./fixed_test [seconds] [seed]
#include <vector>
#include "fixed.h"

#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <flint/arb.h>
#include <random>

using fixed::Limb;
static std::mt19937_64 rnd;
static Limb below(Limb n) { return rnd() % n; }
static void set(arb_t v, const Limb *m, size_t n, int64_t e) {
  fmpz_t z;
  fmpz_init(z);
  fmpz_set_ui_array(z, (const ulong *)m, (slong)n);
  arb_set_fmpz(v, z);
  arb_mul_2exp_si(v, v, e);
  fmpz_clear(z);
}

int main(int argc, char **argv) {
  const double seconds = argc > 1 ? atof(argv[1]) : 10;
  rnd.seed(argc > 2 ? strtoull(argv[2], nullptr, 10) : 1);
  const auto start = std::chrono::steady_clock::now();
  long tried = 0, outside = 0, refused = 0, wrong = 0;
  double worst = 0, worstTrig = 0;
  arb_t x, y, z;
  arb_init(x);
  arb_init(y);
  arb_init(z);
  while (std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() < seconds) {
    const size_t n = 4 + (size_t)below(below(3) ? 16 : fixed::MostLimbs - 3);
    const slong prec = 64 * (slong)n + 120;
    Limb F[fixed::MostLimbs + 1], r[fixed::MostLimbs];
    const int kind = (int)below(7);
    for (size_t i = 0; i <= n; ++i) {
      F[i] = kind == 1 ? ~(Limb)0 : kind == 2 ? 0 : kind == 3 ? (below(2) ? ~(Limb)0 : 0) : rnd();
    }
    F[n] = below(3) ? below(4) : below((Limb)1 << 20);
    if (kind == 4) { // next to a multiple of 1/32768
      const Limb top = F[n - 1] >> 49 << 49;
      std::fill(F, F + n, 0);
      F[n - 1] = top;
    } else if (kind > 4) { // next to a multiple of log 2 or of pi/4
      if (kind == 5) {
        arb_const_log2(x, prec);
      } else {
        arb_const_pi(x, prec);
        arb_mul_2exp_si(x, x, -2);
      }
      arb_mul_ui(x, x, 1 + below(below(2) ? 10 : 1500000), prec);
      arb_mul_2exp_si(x, x, 64 * (slong)n);
      fmpz_t f;
      fmpz_init(f);
      arf_get_fmpz(f, arb_midref(x), ARF_RND_NEAR);
      fmpz_get_ui_array((ulong *)F, (slong)n + 1, f);
      fmpz_clear(f);
    }
    if (kind > 3) {
      const Limb by = below(5);
      if (below(2)) {
        mag::carryInto(F, by);
      } else if (F[0] >= by) {
        F[0] -= by;
      } else if (F[n]) { // some units below
        std::vector<Limb> one(n + 1, 0);
        one[0] = by;
        mag::subN(F, F, one.data(), n + 1);
      }
    }
    const bool neg = below(2);
    int64_t k;
    ++tried;
    if (F[n] >> 20) {
      continue;
    }
    set(x, F, n + 1, -64 * (int64_t)n);
    Limb si[fixed::MostLimbs], co[fixed::MostLimbs];
    bool below0, left;
    if (!fixed::sinCos(F, neg, n, si, below0, co, left)) {
      ++wrong;
    } else {
      if (neg) {
        arb_neg(y, x);
      } else {
        arb_set(y, x);
      }
      for (const bool cosine : {false, true}) {
        if (cosine) {
          arb_cos(z, y, prec);
        } else {
          arb_sin(z, y, prec);
        }
        if (cosine ? left : below0) {
          arb_neg(z, z);
        }
        arb_t w;
        arb_init(w);
        set(w, cosine ? co : si, n, 3 - 64 * (int64_t)n);
        arb_sub(w, w, z, prec);
        arb_mul_2exp_si(w, w, 64 * (int64_t)n - 3);
        const double d = std::abs(arf_get_d(arb_midref(w), ARF_RND_UP));
        arb_clear(w);
        worstTrig = std::max(worstTrig, d);
        if (d > (double)fixed::Error && ++outside < 5) {
          printf("%s outside: %zu limbs, kind %d, wrong by %g units\n", cosine ? "cos" : "sin", n, kind, d);
        }
      }
    }
    if (!fixed::exp(F, neg, n, r, k)) { // only for -x, x next to a multiple of log 2
      arb_const_log2(y, prec);
      arb_div(y, x, y, prec);
      arb_floor(z, y, prec);
      arb_sub(y, y, z, prec);
      ++refused;
      const double part = arf_get_d(arb_midref(y), ARF_RND_NEAR);
      if ((!neg || (part > 0x1p-38 && part < 1 - 0x1p-38)) && ++wrong < 4) {
        printf("refused: %zu limbs, kind %d\n", n, kind);
      }
      continue;
    }
    if (neg) {
      arb_neg(x, x);
    }
    arb_exp(y, x, prec);
    set(z, r, n, k + 3 - 64 * (int64_t)n);
    arb_sub(z, z, y, prec);
    arb_mul_2exp_si(z, z, 64 * (int64_t)n - k - 3);
    const double d = std::abs(arf_get_d(arb_midref(z), ARF_RND_UP));
    worst = std::max(worst, d);
    if (d > (double)fixed::Error) {
      ++outside;
      printf("outside: %zu limbs, kind %d, wrong by %g units\n", n, kind, d);
    }
  }
  printf("%ld numbers, %ld outside, %ld refused, %ld of them for no reason; the largest errors are %.2f for exp and %.2f for sin and cos, of %llu units\n", tried, outside, refused, wrong, worst, worstTrig, (unsigned long long)fixed::Error);
  return outside || wrong ? 1 : 0;
}
