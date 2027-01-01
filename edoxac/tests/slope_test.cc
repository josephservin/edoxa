// The boxes and slopes of runtime/box.h on random formulas, with ends of 64 bits and of 90 (box_long.h). Each is compared with points computed
// to 400 bits: the value has to lie in v, the one in the middle in c, and F x - F m in s (x - m). Not run by tests/run.sh:
//   c++ -std=c++20 -O1 -Iruntime tests/slope_test.cc build/libedoxart.a -o slope_test && ./slope_test
#include "box_long.h"

#include <cstdio>
#include <memory>
#include <random>
using namespace box;

struct Formula {
  char op; // x the argument, n a number, or as in box.h
  double number;
  std::shared_ptr<Formula> a, b;
};
using F = std::shared_ptr<Formula>;
static std::mt19937_64 rnd(5);
static double unit() { return (double)(rnd() >> 11) / 9007199254740992.0; }

static F random(int depth) {
  if (depth == 0 || rnd() % 8 == 0) {
    return std::make_shared<Formula>(Formula{rnd() % 4 ? 'x' : 'n', (unit() - 0.5) * 4, {}, {}});
  }
  const char op = "+-**/^~|<>vlesca+*<"[rnd() % 19]; // ^ is the square
  F a = random(depth - 1);
  const bool two = op == '+' || op == '-' || op == '*' || op == '/' || op == '<' || op == '>';
  return std::make_shared<Formula>(Formula{op, 0, a, two ? random(depth - 1) : a});
}

static End endOf(double d, const End &) {
  int e;
  const double f = std::frexp(std::fabs(d), &e);
  return d == 0 ? End{} : End{(uint64_t)std::ldexp(f, 64), e - 64, d < 0};
}
static LongEnd endOf(double d, const LongEnd &) {
  const End a = endOf(d, End{});
  return {mag::ofLimb(a.m), a.e, a.neg};
}
static LongEnd longOf(const End &a) { return {mag::ofLimb(a.m), a.e, a.neg}; }
static LongEnd longOf(const LongEnd &a) { return a; }

template <class E> static bool value(char op, const BoxOf<E> &x, const BoxOf<E> &y, BoxOf<E> &z) {
  switch (op) {
  case '+': z = add(x, y); return true;
  case '-': z = add(x, minus(y)); return true;
  case '*': z = multiply(x, y); return true;
  case '^': z = square(x); return true;
  case '/': return divide(x, y, z);
  case '~': z = minus(x); return true;
  case '|': z = absolute(x); return true;
  case '<': z = smaller(x, y); return true;
  case '>': z = larger(x, y); return true;
  }
  return function(op, x, z);
}
template <class E> static bool walk(const Formula &f, const Slope<E> &arg, Slope<E> &z) {
  if (f.op == 'x') {
    z = arg;
    return true;
  }
  if (f.op == 'n') {
    const E n = endOf(f.number, E{});
    z = fixedAt(BoxOf<E>{n, n});
    return true;
  }
  Slope<E> x, y;
  if (!walk(*f.a, arg, x) || !walk(*f.b, arg, y) || !value(f.op, x.v, y.v, z.v) || !fits(z.v)) {
    return false;
  }
  z.fixed = x.fixed && y.fixed;
  if (z.fixed) {
    z.c = z.v;
    return true;
  }
  if (!value(f.op, x.c, y.c, z.c)) {
    z.c = z.v;
  }
  z.known = x.known && y.known && slopeOf(f.op == '^' ? '*' : f.op, f.op == '^', x, y, z, z.s) && fits(z.s);
  return true;
}
static bool point(const Formula &f, double x, LongBox &z) { // to 400 bits
  LongBits = 400;
  Slope<LongEnd> y;
  const LongEnd a = endOf(x, LongEnd{}), one = power(0, a);
  const bool good = walk(f, {{a, a}, {a, a}, {one, one}, false, true}, y);
  z = y.v;
  return good;
}

static long walks, slopes, points, wrong, tight;
template <class E> static void test(const Formula &f, double from, double to, int bits) {
  LongBits = bits;
  const double m = (from + to) / 2;
  const E a = endOf(from, E{}), b = endOf(to, E{}), c = endOf(m, E{}), one = power(0, E{});
  const Slope<E> arg{{a, b}, {c, c}, {one, one}, false, true};
  Slope<E> z;
  if (!walk(f, arg, z)) {
    return;
  }
  ++walks;
  slopes += z.known && !z.fixed;
  Slope<E> w = z;
  narrow(w, arg);
  tight += compare(w.v.lo, z.v.lo) > 0 && compare(w.v.hi, z.v.hi) < 0;
  LongBox middle;
  if (!point(f, m, middle)) { // a hair next to a place without a value
    return;
  }
  auto holds = [](const LongBox &z, const LongBox &p) { return compare(z.lo, p.hi) <= 0 && compare(z.hi, p.lo) >= 0; };
  bool good = holds({longOf(z.c.lo), longOf(z.c.hi)}, middle);
  for (int i = 0; i <= 12; i++) {
    const double x = i < 12 ? from + (to - from) * i / 12 : to;
    LongBox y;
    if (x < from || x > to || !point(f, x, y)) {
      continue;
    }
    ++points;
    good &= holds({longOf(z.v.lo), longOf(z.v.hi)}, y) && holds({longOf(w.v.lo), longOf(w.v.hi)}, y);
    if (!z.fixed && z.known) {
      const LongEnd d = add(endOf(x, LongEnd{}), minus(endOf(m, LongEnd{})), true); // exact: a few more than 53 bits
      good &= holds(multiply(LongBox{longOf(z.s.lo), longOf(z.s.hi)}, LongBox{d, d}), add(y, minus(middle)));
    }
  }
  wrong += !good;
}

// The operations on long ends alone, also of very different size: 90 bits against 3000, which are exact for + and *. Downwards and upwards
// the result has to be no further off than one unit of the last place
static long operations, off;
static void ends() {
  auto any = [] {
    LongEnd a{mag::ofLimb(rnd() >> rnd() % 64), (int64_t)(rnd() % 600) - 300, (rnd() & 1) != 0};
    if (rnd() & 1) {
      a.m = mag::addMag(mag::shiftLeft(a.m, 1 + rnd() % 64), mag::ofLimb(rnd() & 1));
    }
    return a.m.empty() ? LongEnd{} : a;
  };
  const LongEnd a = any(), b = any();
  for (int op = 0; op < 3; op++) {
    auto of = [&](int64_t bits, bool up) {
      LongBits = bits;
      return op == 0 ? add(a, b, up) : op == 1 ? multiply(a, b, up) : divide(a, b, up);
    };
    if (op == 2 && !sign(b)) {
      continue;
    }
    ++operations;
    const LongEnd lo = of(90, false), hi = of(90, true), exactLo = of(3000, false), exactHi = of(3000, true);
    LongBits = 3000;
    const LongEnd width = add(hi, minus(lo), true);
    off += compare(lo, exactLo) > 0 || compare(hi, exactHi) < 0 || (sign(width) && top(width) > top(sign(hi) ? hi : lo) - 88);
  }
}

int main(int n, char **a) {
  const int rounds = n > 1 ? atoi(a[1]) : 30000;
  for (int i = 0; i < rounds; i++) {
    const F f = random(1 + (int)(rnd() % 4));
    const double from = (unit() - 0.5) * 6, to = from + std::pow(10, -9 * unit() * unit()) * 2;
    test<End>(*f, from, to, 64);
    test<LongEnd>(*f, from, to, 90);
  }
  for (int i = 0; i < 10 * rounds; i++) {
    ends();
  }
  printf("%ld operations on ends, %ld wrong\n", operations, off);
  printf("%ld walks, %ld with slopes, %ld made narrower at both ends, %ld points, %ld wrong\n", walks, slopes, tight, points, wrong);
  return wrong || off || slopes < walks / 3;
}
