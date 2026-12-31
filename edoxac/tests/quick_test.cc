// runtime/quick.h against Arb: the middle of the ball, on random numbers, next to the borders of the tables and next to multiples of log 2. Not
// part of "make test", since it needs FLINT 3:
//   c++ -std=c++20 -O2 -Iruntime tests/quick_test.cc -lflint -lgmp -o quick_test && ./quick_test [seconds] [seed]
#include "quick.h"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <flint/arb.h>
#include <random>

using Wide = unsigned __int128;
static std::mt19937_64 rnd;
static int64_t below(int64_t n) { return (int64_t)(rnd() % (uint64_t)n); }
static void set(arb_t v, Wide m, int64_t e, bool neg) {
  fmpz_t z;
  fmpz_init(z);
  fmpz_set_ui(z, (ulong)(m >> 64));
  fmpz_mul_2exp(z, z, 64);
  fmpz_add_ui(z, z, (ulong)m);
  if (neg) {
    fmpz_neg(z, z);
  }
  arb_set_fmpz(v, z);
  arb_mul_2exp_si(v, v, e);
  fmpz_clear(z);
}

int main(int argc, char **argv) {
  const double seconds = argc > 1 ? atof(argv[1]) : 10;
  rnd.seed(argc > 2 ? strtoull(argv[2], nullptr, 10) : 1);
  const auto start = std::chrono::steady_clock::now();
  arb_t x, y;
  arb_init(x);
  arb_init(y);
  long cases = 0, others = 0, wrong = 0;
  double worst = 0;
  while (std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() < seconds && wrong < 5) {
    Ball128 a, z;
    const int kind = (int)below(4), len = 1 + (int)below(120);
    const int64_t p = 4 + below(112 - 4 + 1);
    if (kind < 2) {
      a.m = ((Wide)rnd() << 64 | rnd()) >> (128 - len);
      a.e = below(40) - 20 - len - (below(4) ? 0 : below(150));
    } else { // a multiple of 1/1024 or of log 2, and a little more or less, with 100 bits behind the point
      const Wide log2 = quick::W(quick::Log2[2], quick::Log2[1]) >> 28;
      a.m = (kind == 2 ? (Wide)(1 + below(1 << 20)) << 90 : log2 * (Wide)(1 + below(100000))) + (Wide)below(9) - 4;
      a.e = -100;
    }
    a.neg = below(2);
    if (!quick::exp(a, p, z)) {
      ++others;
      continue;
    }
    ++cases;
    set(x, a.m, a.e, a.neg);
    arb_exp(x, x, 500);
    set(y, z.m, z.e, false);
    arb_sub(y, y, x, 500);
    arb_mul_2exp_si(y, y, -z.e);
    const double d = std::abs(arf_get_d(arb_midref(y), ARF_RND_UP));
    worst = std::max(worst, d / z.r);
    if (d > z.r) {
      ++wrong;
      printf("outside: 2^%lld * %016llx%016llx, %lld bits\n", (long long)a.e, (unsigned long long)(a.m >> 64), (unsigned long long)a.m, (long long)p);
    }
  }
  printf("%ld results, %ld not for quick.h: %ld outside of the ball; the largest distance is %.2f of the error\n", cases, others, wrong, worst);
  return wrong != 0;
}
