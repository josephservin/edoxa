// chains.py and limbs.ll against runtime/mag.h: right? and how fast?
#include "mag.h"
#include <chrono>
#include <cstdio>
#include <cstring>
#include <random>
using namespace mag;
typedef Limb Add(Limb *, const Limb *, const Limb *, size_t);
typedef Limb Mul(Limb *, const Limb *, size_t, Limb);
extern "C" Add addn, add4, add8, add16;
extern "C" Mul addmul, mul4, mul8, mul16;
template <class F> double ns(size_t n, F f) {
  using K = std::chrono::steady_clock;
  double best = 1e99;
  for (int k = 0; k < 100; k++) {
    auto s = K::now();
    for (int i = 0; i < 10000; i++) f();
    best = std::min(best, std::chrono::duration<double>(K::now() - s).count());
  }
  return best * 1e9 / 10000 / n;
}
int main() {
  std::mt19937_64 R(7);
  Limb a[192], b[192], r[192], s[192], o[192];
  volatile Limb v = 0;
  long bad = 0, all = 0;
  for (int k = 0; k < 300000; k++) {
    size_t n = 16 * (1 + R() % 4);
    Limb y = R() % 4 ? R() : ~0ull, c = 0, d = 0;
    for (size_t i = 0; i < n; i++) a[i] = R() % 3 ? R() : ~0ull, o[i] = R() % 3 ? R() : 0 - R() % 2;
    for (size_t i = 0; i < n; i++) {
      Wide p = (Wide)a[i] * y + o[i] + c, q = (Wide)a[i] + o[i] + d;
      s[i] = (Limb)p, c = (Limb)(p >> 64), b[i] = (Limb)q, d = (Limb)(q >> 64);
    }
    auto mul = [&](Mul *f, size_t w) { memcpy(r, o, 8 * n); bad += f(r, a, n / w, y) != c || memcmp(r, s, 8 * n); all++; };
    auto add = [&](Add *f, size_t w) { bad += f(r, a, o, n / w) != d || memcmp(r, b, 8 * n); all++; };
    mul(addmul, 4), mul(mul4, 4), mul(mul8, 8), mul(mul16, 16), add(addn, 4), add(add4, 4), add(add8, 8), add(add16, 16);
  }
  printf("wrong: %ld of %ld\nns for a limb    i320   4      8      16     assembly\n", bad, all);
  Limb y = R();
  for (size_t n : {16, 48, 192}) {
    auto mul = [&](Mul *f, size_t w) { return ns(n, [&] { v = v + f(r, a, n / w, y); }); };
    auto add = [&](Add *f, size_t w) { return ns(n, [&] { v = v + f(r, a, o, n / w); }); };
    printf("%3zu product      %.3f  %.3f  %.3f  %.3f  %.3f\n", n, mul(addmul, 4), mul(mul4, 4), mul(mul8, 8), mul(mul16, 16), ns(n, [&] { v = v + addMul(r, a, n, y); }));
    printf("%3zu sum          %.3f  %.3f  %.3f  %.3f  %.3f\n", n, add(addn, 4), add(add4, 4), add(add8, 8), add(add16, 16), ns(n, [&] { v = v + addN(r, a, o, n); }));
  }
  return bad != 0;
}
