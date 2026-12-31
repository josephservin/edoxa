// runtime/quick.h and quick256.h against Arb: the middle of the ball, on random numbers, next to the borders of the tables and next to multiples of log 2 and of a
// quarter turn. Not
// part of "make test", since it needs FLINT 3:
//   c++ -std=c++20 -O2 -Iruntime tests/quick_test.cc -lflint -lgmp -o quick_test && ./quick_test [seconds] [seed]
#include "quick.h"
#include "quick256.h"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <flint/arb.h>
#include <random>

using Wide = unsigned __int128;
static std::mt19937_64 rnd;
static long missed = 0, arcs256 = 0;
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

// Is v in the ball z? Else a message; worst is the largest distance, as a part of the error
static bool holds(const char *what, const Ball128 &z, const arb_t v, const Ball128 &a, int64_t p, double &worst) {
  arb_t y;
  arb_init(y);
  set(y, z.m, z.e, z.neg);
  arb_sub(y, y, v, 500);
  arb_mul_2exp_si(y, y, -z.e);
  const double d = std::abs(arf_get_d(arb_midref(y), ARF_RND_UP));
  arb_clear(y);
  worst = std::max(worst, d / z.r);
  if (d > z.r) {
    printf("%s outside: %s2^%lld * %016llx%016llx, %lld bits\n", what, a.neg ? "-" : "", (long long)a.e, (unsigned long long)(a.m >> 64),
           (unsigned long long)a.m, (long long)p);
  }
  return d <= z.r;
}

// e^x, sin x, cos x, log |x| and arctan |x| with 256 bits for a random x, or one next to a multiple of 1/32768, of log 2 or of pi/4. Is it right? tried: was x for it?
static bool with256(bool &tried, double &worst, double &worst2, double &worst3, double &worst4) {
  const int kind = (int)below(5);
  uint64_t m[4] = {rnd(), rnd(), rnd(), rnd()};
  size_t n = 1 + (size_t)below(4);
  int64_t e = below(40) - 20 - 64 * (int64_t)n - (below(4) ? 0 : below(300));
  m[n - 1] >>= below(64);
  arb_t x, y, z;
  arb_init(x);
  arb_init(y);
  arb_init(z);
  if (kind > 1) { // with 230 bits behind the point
    if (kind == 2) {
      arb_set_si(x, 1 + below(below(2) ? 32768 : 1 << 28));
      arb_mul_2exp_si(x, x, -15);
    } else {
      kind == 3 ? arb_const_log2(x, 500) : arb_const_pi(x, 500);
      arb_mul_2exp_si(x, x, kind == 3 ? 0 : -2);
      arb_mul_si(x, x, 1 + below(below(2) ? 10 : 100000), 500);
    }
    arb_mul_2exp_si(x, x, e = 230);
    fmpz_t f;
    fmpz_init(f);
    arf_get_fmpz(f, arb_midref(x), ARF_RND_NEAR);
    fmpz_add_si(f, f, below(9) - 4);
    fmpz_get_ui_array((ulong *)m, 4, f);
    fmpz_clear(f);
    n = 4;
    e = -230;
  }
  while (n && !m[n - 1]) {
    --n;
  }
  const bool neg = below(2);
  quick256::Quad q;
  int64_t k;
  bool right = true;
  const auto put = [](arb_t v, const uint64_t *m, slong n, slong e, bool neg) {
    fmpz_t f;
    fmpz_init(f);
    fmpz_set_ui_array(f, (const ulong *)m, n);
    arb_set_fmpz(v, f);
    arb_mul_2exp_si(v, v, e);
    if (neg) {
      arb_neg(v, v);
    }
    fmpz_clear(f);
  };
  const auto check = [&](const char *what, const quick256::Quad &q, bool minus, int64_t k, double &worst) { // y is right
    put(z, q.v, 4, k - 254, minus);
    arb_sub(y, y, z, 600);
    arb_mul_2exp_si(y, y, 254 - k);
    const double d = std::abs(arf_get_d(arb_midref(y), ARF_RND_UP)) / (double)quick256::Error;
    worst = std::max(worst, d);
    if (d > 1) {
      right = false;
      printf("%s with 256 bits outside: %s2^%lld * %016llx%016llx%016llx%016llx\n", what, neg ? "-" : "", (long long)e, (unsigned long long)(n > 3 ? m[3] : 0),
             (unsigned long long)(n > 2 ? m[2] : 0), (unsigned long long)(n > 1 ? m[1] : 0), (unsigned long long)m[0]);
    }
  };
  if (n) {
    put(x, m, (slong)n, e, neg);
  }
  if ((tried = quick256::exp(m, n, e, neg, q, k))) {
    arb_exp(y, x, 600);
    check("exp", q, false, k, worst);
  }
  bool minus, left;
  if (quick256::Quad c; quick256::sinCos(m, n, e, neg, 4, q, minus, c, left)) {
    arb_sin(y, x, 600);
    check("sin", q, minus, 0, worst2);
    arb_cos(y, x, 600);
    check("cos", c, left, 0, worst2);
  }
  uint64_t s[5];
  if (kind == 4 && below(2)) { // a little below 1, or below a power of 2
    m[3] = m[2] = ~(uint64_t)0;
    n = 4;
    e = -256 + below(3);
  } else if (kind == 4) { // a little above
    m[3] = 1;
    m[2] = below(2) ? 0 : (uint64_t)below(1 << 20);
    m[1] = below(2) ? 0 : m[1];
    m[0] = m[1] || below(2) ? m[0] : 0;
    n = 4;
    e = -193 + below(3);
  } else if (kind == 0) {
    e += below(4000) - 2000;
  }
  const bool done = n && quick256::log(m, n, e, -1000, s, minus);
  missed += !done; // only 0, 1 and what is far away
  if (done) {
    put(x, m, (slong)n, e, false);
    arb_log(y, x, 700);
    put(z, s, 5, -256, minus);
    arb_sub(y, y, z, 700);
    arb_mul_2exp_si(y, y, 256);
    const double d = std::abs(arf_get_d(arb_midref(y), ARF_RND_UP)) / (double)quick256::LogError;
    worst3 = std::max(worst3, d);
    if (d > 1) {
      right = false;
      printf("log with 256 bits outside: 2^%lld * %016llx%016llx%016llx%016llx\n", (long long)e, (unsigned long long)(n > 3 ? m[3] : 0),
             (unsigned long long)(n > 2 ? m[2] : 0), (unsigned long long)(n > 1 ? m[1] : 0), (unsigned long long)m[0]);
    }
  }
  if (kind == 1) { // from 2^-240 to 2^70
    e = below(310) - 240 - 64 * (int64_t)n;
  } else if (kind == 2) { // next to i/64, or 64/i
    const int64_t i = 1 + below(64);
    arb_set_si(x, below(2) ? i : 64);
    arb_div_si(x, x, arb_equal_si(x, i) ? 64 : i, 500);
    arb_mul_2exp_si(x, x, 240);
    fmpz_t f;
    fmpz_init(f);
    arf_get_fmpz(f, arb_midref(x), ARF_RND_NEAR);
    fmpz_add_si(f, f, below(9) - 4);
    fmpz_get_ui_array((ulong *)m, 4, f);
    fmpz_clear(f);
    n = 4;
    e = -240;
  }
  if (n && quick256::arctan(m, n, e, -1000, s)) {
    ++arcs256;
    put(x, m, (slong)n, e, false);
    arb_atan(y, x, 700);
    put(z, s, 5, -256, false);
    arb_sub(y, y, z, 700);
    arb_mul_2exp_si(y, y, 256);
    const double d = std::abs(arf_get_d(arb_midref(y), ARF_RND_UP)) / (double)quick256::ArctanError;
    worst4 = std::max(worst4, d);
    if (d > 1) {
      right = false;
      printf("arctan with 256 bits outside: 2^%lld * %016llx%016llx%016llx%016llx\n", (long long)e, (unsigned long long)(n > 3 ? m[3] : 0),
             (unsigned long long)(n > 2 ? m[2] : 0), (unsigned long long)(n > 1 ? m[1] : 0), (unsigned long long)m[0]);
    }
  } else if (const int64_t l = n ? (int64_t)(n - 1) * 64 + ball64::length(m[n - 1]) + e : 65; l <= 64 && l >= -1244) {
    right = false;
    printf("arctan with 256 bits gives nothing: 2^%lld * %016llx (%d limbs)\n", (long long)e, (unsigned long long)m[n - 1], (int)n);
  }
  arb_clear(x);
  arb_clear(y);
  arb_clear(z);
  return right;
}

int main(int argc, char **argv) {
  const double seconds = argc > 1 ? atof(argv[1]) : 10;
  rnd.seed(argc > 2 ? strtoull(argv[2], nullptr, 10) : 1);
  const auto start = std::chrono::steady_clock::now();
  arb_t x, y, w;
  arb_init(x);
  arb_init(y);
  arb_init(w);
  long cases = 0, turns = 0, logs = 0, arcs = 0, more = 0, others = 0, wrong = 0;
  double worst = 0, worse = 0, most = 0, far = 0, long256 = 0, trig256 = 0, log256 = 0, arctan256 = 0;
  while (std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() < seconds && wrong < 5) {
    Ball128 a, z, c;
    const int kind = (int)below(5), len = 1 + (int)below(120);
    const int64_t p = 4 + below(112 - 4 + 1);
    if (kind < 2) {
      a.m = ((Wide)rnd() << 64 | rnd()) >> (128 - len);
      a.e = below(40) - 20 - len - (below(4) ? 0 : below(150));
    } else { // a multiple of 1/1024, of log 2 or of pi / 4, and a little more or less, with 100 bits behind the point
      const Wide log2 = quick::W(quick::Log2[2], quick::Log2[1]) >> 28, quarter = quick::W(quick::Quarter[2], quick::Quarter[1]) >> 28;
      a.m = (kind == 2 ? (Wide)(1 + below(1 << 20)) << 90 : (kind == 3 ? log2 : quarter) * (Wide)(1 + below(below(2) ? 10 : 100000))) + (Wide)below(9) - 4;
      a.e = -100;
    }
    a.neg = below(2);
    set(x, a.m, a.e, a.neg);
    if (Ball128 b = a; b.m) {
      b.neg = false;
      if (kind == 0) { // of any size, or close to 1
        b.e = below(4000) - 2000;
      } else if (kind == 1) {
        b.m = ((Wide)1 << 110) + (Wide)rnd() - ((Wide)1 << 63);
        b.e = -110 + (below(2) ? below(3) - 1 : 0);
      }
      if (quick::log(b, p, z)) {
        ++logs;
        set(y, b.m, b.e, false);
        arb_log(y, y, 500);
        wrong += !holds("log", z, y, b, p, most);
      } else {
        ++others;
      }
    }
    Ball128 b = a;
    if (kind == 2) { // next to i/64, or 64/i
      const int64_t i = 1 + below(64);
      b.m = (below(2) ? ((Wide)i << 100) / 64 : ((Wide)64 << 100) / (Wide)i) + (Wide)below(9) - 4;
    } else if (kind == 0) {
      b.e = below(180) - 115 - len;
    }
    if (quick::arctan(b, p, z)) {
      ++arcs;
      set(y, b.m, b.e, b.neg);
      arb_atan(y, y, 500);
      wrong += !holds("arctan", z, y, b, p, far);
    } else {
      ++others;
    }
    if (quick::exp(a, p, z)) {
      ++cases;
      arb_exp(y, x, 500);
      wrong += !holds("exp", z, y, a, p, worst);
    } else {
      ++others;
    }
    bool tried;
    wrong += !with256(tried, long256, trig256, log256, arctan256);
    ++(tried ? more : others);
    if (quick::sinCos(a, p, z, c)) {
      ++turns;
      arb_sin_cos(y, w, x, 500);
      wrong += !holds("sin", z, y, a, p, worse) + !holds("cos", c, w, a, p, worse);
    } else {
      ++others;
    }
  }
  printf("exp %ld, sin and cos %ld, log %ld, arctan %ld, not for quick.h %ld: %ld outside of the ball; the largest distance is %.2f, %.2f, %.2f and %.2f of the error\n", cases, turns,
         logs, arcs, others, wrong, worst, worse, most, far);
  printf("exp, sin, cos and log with 256 bits %ld: the largest distance is %.2f, %.2f and %.2f of the error; %ld logarithms not for quick256.h\n", more, long256, trig256, log256, missed);
  printf("arctan with 256 bits %ld: %.2f of the error\n", arcs256, arctan256);
  return wrong != 0;
}
