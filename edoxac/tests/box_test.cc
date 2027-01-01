// The functions of runtime/box.h on random boxes: against the processor at 201 places in each, and at both ends against 112 bits of
// runtime/functions.h. Not run by tests/run.sh:
//   c++ -std=c++20 -O1 -Iruntime tests/box_test.cc build/libedoxart.a -o box_test && ./box_test
#include "ball128.h"
#include "box.h"

#include <cmath>
#include <cstdio>
#include <random>
using namespace box;

bool shortFunction(char f, const Ball128 &x, int64_t bits, Ball128 &z); // bigint.cc

static End endOf(double d) {
  int e;
  const double f = std::frexp(std::fabs(d), &e);
  return d == 0 ? End{} : End{(uint64_t)std::ldexp(f, 64), e - 64, d < 0};
}
static double toDouble(const End &a) { return (a.neg ? -1 : 1) * std::ldexp((double)a.m, (int)a.e); }

// Does z hold f a, as far as 112 bits tell?
static long compared = 0;
static bool holds(char f, double a, const Box &z) {
  const End x = endOf(a);
  Ball128 y;
  if (f == 'v' || !shortFunction(f, {x.m, 0, x.e, x.neg}, 112, y) || y.m <= y.r) {
    return true;
  }
  ++compared;
  // z.lo <= y + its error, and z.hi >= y - its error, exactly: both are brought to the exponent of y
  auto scaled = [&](const End &a, bool up) -> __int128 { // rounded only if it is much smaller than y
    const int64_t k = a.e - y.e;
    const __int128 m = k > 62 ? (__int128)1 << 126 : k >= 0 ? (__int128)a.m << k : (__int128)ball64::shiftRight(a.m, -k) + (up != a.neg && k < 0);
    return a.neg ? -m : m;
  };
  const __int128 m = y.neg ? -(__int128)y.m : (__int128)y.m;
  return scaled(z.lo, false) <= m + y.r && scaled(z.hi, true) >= m - y.r;
}

int main() {
  std::mt19937_64 random(3);
  auto unit = [&] { return (double)(random() >> 11) / 9007199254740992.0; };
  long boxes = 0, bad = 0, none = 0, wide = 0;
  for (int i = 0; i < 400000; i++) {
    const char f = "sclaev"[i % 6];
    double a = (unit() - 0.5) * (i % 5 ? 20 : 2000);
    a = f == 'l' || f == 'v' ? std::fabs(a) + (f == 'l' ? 1e-9 : 0) : f == 'e' ? std::fmod(a, 20) : a;
    const double b = i % 7 ? a + std::pow(10, -6 + 7 * unit()) : a;
    Box z;
    if (!function(f, {endOf(a), endOf(b)}, z)) {
      ++none;
      continue;
    }
    ++boxes;
    bool good = compare(z.lo, z.hi) <= 0 && holds(f, a, z) && holds(f, b, z);
    const double lo = toDouble(z.lo), hi = toDouble(z.hi);
    double least = INFINITY, most = -INFINITY;
    for (int k = 0; k <= 200; k++) {
      const double x = std::min(a + (b - a) * k / 200, b);
      const double y = f == 's' ? std::sin(x) : f == 'c' ? std::cos(x) : f == 'l' ? std::log(x) : f == 'a' ? std::atan(x) : f == 'e' ? std::exp(x) : std::sqrt(x);
      const double off = 4e-16 * (std::fabs(y) + 1e-3); // of the processor
      least = std::min(least, y);
      most = std::max(most, y);
      good &= y >= lo - off && y <= hi + off;
    }
    bad += !good;
    wide += (least - lo) + (hi - most) > 1e-3 * (most - least) + 1e-12 * (1 + std::fabs(most));
  }
  printf("%ld boxes, %ld wrong, %ld much too wide, %ld without an answer; %ld ends compared with 112 bits\n", boxes, bad, wide, none, compared);
  return bad || compared < boxes;
}
