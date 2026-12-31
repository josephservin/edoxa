// runtime/ball128.h, and + - and n / d of runtime/ball64.h, against the same operations in GMP, written down as in runtime/bigint.cc and lib/precise_reals.edoxa. Not part of
// "make test", since it needs GMP:
//   c++ -std=c++20 -O2 -Iruntime tests/ball128_test.cc -lgmpxx -lgmp -o ball128_test && ./ball128_test [seconds] [seed]
#include "ball128.h"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <gmpxx.h>
#include <numeric>
#include <random>

using Z = mpz_class;
using Wide = unsigned __int128;
static std::mt19937_64 rnd;
static int64_t below(int64_t n) { return (int64_t)(rnd() % (uint64_t)n); }

struct Ball {
  Z m, r;
  int64_t e;
};
struct Stopped {}; // more bits are needed, or an error
static int64_t length(const Z &a) { return a == 0 ? 0 : (int64_t)mpz_sizeinbase(a.get_mpz_t(), 2); }
static Z shift(const Z &a, int64_t k) { // rounded down
  Z b;
  if (k >= 0) {
    mpz_mul_2exp(b.get_mpz_t(), a.get_mpz_t(), (size_t)k);
  } else {
    mpz_fdiv_q_2exp(b.get_mpz_t(), a.get_mpz_t(), (size_t)-k);
  }
  return b;
}
static Z shiftUp(const Z &a, int64_t k) { return -shift(-a, k); }
static Z quotientUp(const Z &a, const Z &b) {
  Z q;
  mpz_cdiv_q(q.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return q;
}
static Ball rounded(Z m, Z r, int64_t e, int64_t bits) {
  if (int64_t k = std::max(length(m) - bits, length(r) - 32); k > 0) {
    bool exact = r == 0 && shift(shift(m, -k), k) == m;
    m = shift(m, -k);
    r = exact ? Z(0) : Z(shiftUp(r, -k) + 1);
    e += k;
  }
  if (r != 0 && length(r) + e > 0 && 2 * r >= abs(m)) {
    throw Stopped();
  }
  return {m, r, e};
}
static void move(Ball &b, int64_t e) {
  if (b.m != 0 || b.r != 0) {
    const int64_t k = b.e - e;
    b.m = shift(b.m, k);
    b.r = k >= 0 ? shift(b.r, k) : Z(shiftUp(b.r, k) + 1);
  }
  b.e = e;
}
static Ball operation(char op, Ball x, Ball y, int64_t bits) {
  if (op == '-') {
    y.m = -y.m;
  }
  const bool nx = x.m == 0 && x.r == 0, ny = y.m == 0 && y.r == 0;
  if (op == '+' || op == '-' || op == '<' || op == '>') {
    const int64_t e = nx ? y.e : ny ? x.e : std::max(std::min(x.e, y.e), std::max(x.e + length(x.m), y.e + length(y.m)) - bits - 2);
    if (op == '>') {
      x.m = -x.m, y.m = -y.m;
    }
    move(x, e);
    move(y, e);
    if (op == '+' || op == '-') {
      return rounded(x.m + y.m, x.r + y.r, e, bits);
    }
    const Z lo = std::min(Z(x.m - x.r), Z(y.m - y.r)), hi = std::min(Z(x.m + x.r), Z(y.m + y.r));
    Ball z = rounded(lo + hi, hi - lo, e - 1, bits);
    if (op == '>') {
      z.m = -z.m;
    }
    return z;
  }
  if (op == '*') {
    return rounded(x.m * y.m, abs(x.m) * y.r + abs(y.m) * x.r + x.r * y.r, x.e + y.e, bits);
  }
  if (op == '/') {
    if (abs(y.m) <= y.r) {
      throw Stopped();
    }
    int64_t good = bits;
    for (const Ball *b : {&x, &y}) {
      good = b->r == 0 ? good : std::min(good, length(b->m) - length(b->r) + 34);
    }
    const int64_t k = std::max<int64_t>(0, good + length(y.m) - length(x.m) + 2);
    const Z a = shift(abs(x.m), k), n = abs(y.m);
    Z q = a / n;
    const Z r = quotientUp(shift(abs(x.m) * y.r + n * x.r, k), n * (n - y.r)) + (q * n != a);
    if (sgn(x.m) * sgn(y.m) < 0) {
      q = -q;
    }
    return rounded(q, r, x.e - y.e - k, bits);
  }
  if (nx) {
    return {0, 0, 0};
  }
  if (x.m <= x.r) {
    throw Stopped(); // the library may give a ball around 0 here
  }
  const int64_t k = 2 * std::max<int64_t>(0, bits - length(x.m) / 2 + 2) + (((x.e % 2) + 2) % 2);
  const Z a = shift(x.m, k), s = sqrt(a);
  return rounded(s, quotientUp(shift(x.r, k), s) + (s * s != a), (x.e - k) / 2, bits);
}

static Z ofWide(Wide a) { return (Z((unsigned long)(uint64_t)(a >> 64)) << 64) + Z((unsigned long)(uint64_t)a); }
static Ball128 random(int64_t bits) {
  Ball128 b;
  const int how = (int)below(8);
  const int64_t n = how == 0 ? below(20) : how < 3 ? below(bits + 1) : bits; // many have the full length, as in a run
  b.m = how == 3 ? ~(Wide)0 : how == 4 ? (Wide)1 << 127 : (Wide)rnd() << 64 | rnd();
  if (how == 5) {
    b.m ^= b.m << 40 ^ b.m >> 50 ^ b.m;
  }
  b.m = n ? b.m >> (128 - n) : 0;
  b.r = below(4) ? (uint32_t)(rnd() >> (32 + below(32))) : below(2) ? 0 : (uint32_t)below(3);
  b.e = below(3) ? -n + below(9) - 4 : below(400) - 200;
  b.neg = below(2) && b.m;
  return b;
}
static Ball ofBall(const Ball128 &b) { return {b.neg ? Z(-ofWide(b.m)) : ofWide(b.m), Z((unsigned long)b.r), b.e}; }

int main(int argc, char **argv) {
  const double seconds = argc > 1 ? atof(argv[1]) : 10;
  rnd.seed(argc > 2 ? (uint64_t)atoll(argv[2]) : 1);
  const char Ops[] = "+-*/v<>qasf"; // a, s and f are +, - and n / d of ball64.h
  constexpr int Many = 11;
  long done[Many] = {}, left[Many] = {};
  const auto start = std::chrono::steady_clock::now();
  for (long n = 0; n % 4096 || std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() < seconds; ++n) {
    const int o = (int)below(Many);
    // The functions of functions.h have fewer than 64 bits too, and then operands that are longer
    const bool first = o >= 8;
    const int64_t bits = first ? 64 : below(2) ? 64 + below(ball128::MostBits - 63) : 4 + below(ball128::MostBits - 3);
    Ball128 x = random(first || below(3) ? bits : ball128::MostBits), y = random(first || below(3) ? bits : ball128::MostBits), z;
    char op = first ? "+-q"[o - 8] : Ops[o];
    bool there = false;
    if (op == 'v' && below(8)) {
      x.neg = false;
    }
    if ((op == '+' || op == '-') && below(2)) { // as in a long sum: x has all its bits, and y ends below it
      x.m |= (Wide)1 << (bits - 1);
      x.m &= ((Wide)1 << bits) - 1;
      y.e = x.e - 2 - below(below(2) ? 6 : 130);
    }
    if (op == 'q') {
      int64_t a = (int64_t)(rnd() >> (8 + below(56))) - below(2) * 1000, b = 2 + (int64_t)(rnd() >> (8 + below(50)));
      const int64_t g = std::gcd(a, b); // in lowest terms, as all fractions are
      a /= g, b /= g;
      if (b == 1) {
        continue;
      }
      x = ball128::whole(a), y = ball128::whole(b);
      if (Ball64 c; first) {
        there = ball64::fraction(a, b, c);
        z = {c.m, c.r, c.e, c.neg};
      } else {
        there = ball128::fraction(a, b, bits, z);
      }
      op = '/';
    } else if (first) {
      Ball64 c;
      there = ball64::add({(uint64_t)x.m, x.r, (int32_t)x.e, x.neg}, {(uint64_t)y.m, y.r, (int32_t)y.e, y.neg}, op == '-', c);
      z = {c.m, c.r, c.e, c.neg};
    } else {
      there = op == '+' ? ball128::add(x, y, false, bits, z) : op == '-' ? ball128::add(x, y, true, bits, z)
            : op == '*' ? ball128::multiply(x, y, bits, z) : op == '/' ? ball128::divide(x, y, bits, z)
            : op == 'v' ? ball128::root(x, bits, z) : op == '<' ? ball128::smaller(x, y, bits, z) : ball128::larger(x, y, bits, z);
    }
    bool stopped = false;
    Ball w;
    try {
      w = operation(op, ofBall(x), ofBall(y), bits);
    } catch (Stopped) {
      stopped = true;
    }
    ++done[o];
    left[o] += !there && !stopped;
    if (there) {
      const Ball b = ofBall(z);
      if (stopped || b.m != w.m || b.r != w.r || b.e != w.e) {
        printf("wrong: %c with %lld bits, number %ld%s\n", Ops[o], (long long)bits, n, stopped ? ", there should be none" : "");
        gmp_printf("x %Zd %Zd %lld\ny %Zd %Zd %lld\nis %Zd %Zd %lld\nnot %Zd %Zd %lld\n", ofBall(x).m.get_mpz_t(), ofBall(x).r.get_mpz_t(), (long long)x.e,
                   ofBall(y).m.get_mpz_t(), ofBall(y).r.get_mpz_t(), (long long)y.e, b.m.get_mpz_t(), b.r.get_mpz_t(), (long long)b.e, w.m.get_mpz_t(), w.r.get_mpz_t(), (long long)w.e);
        return 1;
      }
    }
  }
  for (int o = 0; o < Many; ++o) {
    printf("%c: %ld right, %ld left to bigint.cc\n", Ops[o], done[o], left[o]);
  }
}
