// runtime/raw.h against addBalls and mulBalls of runtime/bigint.cc: every word of the result, and the stops, must be the same. And
// runtime/trial.h against the same functions with a negative number of bits: about the same number and error. Not part of "make test". After "make":
//   c++ -std=c++20 -O2 -Iruntime tests/raw_test.cc build/libedoxart.a -o raw_test && ./raw_test [seconds] [seed]
#include <cstddef>
#include <cstdint>
#include <string>
struct Stopped {
  std::string why;
};
[[noreturn]] void stopped(const std::string &why) { throw Stopped{why}; }
#define edoxa_fatal stopped
#define heapAlloc fromArena // every case starts it anew
#include "bigint.cc"

#include <chrono>
#include <cstdio>
#include <random>

alignas(16) static uint64_t arena[1 << 16];
static size_t used = 0;
void *fromArena(HeapKind, size_t n) {
  uint64_t *p = arena + used;
  used += (n + 15) / 16 * 2;
  return used <= std::size(arena) ? p : (fprintf(stderr, "the arena is full\n"), abort(), nullptr);
}

static std::mt19937_64 rnd;
static size_t below(size_t n) { return rnd() % n; }
static Mag number(size_t limbs) { // long runs of 0 and 1 find missing carries
  Mag a(limbs);
  const int how = (int)below(4);
  for (size_t i = 0; i < limbs; ++i) {
    a[i] = how == 0 ? rnd() : how == 1 ? ~(Limb)0 : how == 2 ? 0 : (below(2) ? ~(Limb)0 : 0);
  }
  if (limbs) {
    a[limbs - 1] >>= below(64);
    a[limbs - 1] |= below(2);
    if (below(4) == 0) {
      a[below(limbs)] ^= (Limb)1 << below(64);
    }
  }
  trim(a);
  return a;
}
static uint64_t *words(size_t most) {
  Ball b;
  b.m.m = below(12) ? number(below(3) ? below(most + 1) : below(3)) : Mag();
  b.m.neg = below(2) && !b.m.m.empty();
  switch (below(8)) {
  case 0: b.r = number(2); break;
  case 1: b.r = Mag(); break;
  case 2: b.r = number(1); break;
  default: b.r = Mag{(Limb)(rnd() >> 32 >> below(32)) + 1};
  }
  const int64_t len = lengthOf(b.m.m);
  b.e = (below(3) ? -len : 0) + (int64_t)below(140) - 70;
  b.e += below(10) ? 0 : (int64_t)below(20000) - 10000;
  b.e = below(2000) ? b.e : below(2) ? MaxExponent - (int64_t)below(3) : -MaxExponent + (int64_t)below(3);
  uint64_t *w = pack(b, nullptr);
  return w;
}

// Trials: the numbers differ by less than their errors and 2^-58 of them (of the operands in a sum), and the errors by less than a factor of 4, unless they are as small as that
static int64_t topOf(const Ball &a) { return a.m.m.empty() ? -(1 << 20) : lengthOf(a.m.m) + a.e; }
static bool alike(const Ball &a, const Ball &b, int64_t size) {
  const int64_t all = 1 << 20, top = std::max({topOf(a), topOf(b), size}) - 58;
  const Ball d = addBalls({a.m, {}, a.e}, {b.m, {}, b.e}, all, true);
  const int64_t ra = std::max(top, a.r.empty() ? -all : lengthOf(a.r) + a.e), rb = std::max(top, b.r.empty() ? -all : lengthOf(b.r) + b.e);
  return std::abs(ra - rb) <= 2 && (d.m.m.empty() || lengthOf(d.m.m) + d.e <= std::max(ra, rb) + 1);
}
static bool trials(const BallArg &x, const BallArg &y, char op, size_t &stops) {
  std::string why1, why2;
  Ball a, b;
  int64_t size = -(1 << 20);
  try {
    const BallArg first{rawOperation(op, x, y, -64, nullptr), 0};
    a = unpack(first);
  } catch (const Stopped &s) {
    why1 = s.why;
  }
  try {
    const Ball u = unpack(x), v = unpack(y);
    size = op == '+' || op == '-' ? std::max(topOf(u), topOf(v)) : size;
    b = op == '*' ? mulBalls(u, v, -64) : op == '/' ? divBalls(u, v, -64) : addBalls(u, v, -64, op == '-');
  } catch (const Stopped &s) {
    why2 = s.why;
  }
  stops += !why2.empty();
  if (why1.empty() != why2.empty() || (why1.empty() && !alike(a, b, size))) {
    printf("trials differ: %c: '%s' '%s', errors below 2^%lld and 2^%lld\n", op, why1.c_str(), why2.c_str(), (long long)(lengthOf(a.r) + a.e),
           (long long)(lengthOf(b.r) + b.e));
    return false;
  }
  return true;
}

int main(int argc, char **argv) {
  const double seconds = argc > 1 ? atof(argv[1]) : 10;
  rnd.seed(argc > 2 ? strtoull(argv[2], nullptr, 10) : 1);
  const auto start = std::chrono::steady_clock::now();
  size_t cases = 0, stops = 0, longer = 0, wrong = 0, tried = 0, stopped = 0;
  while (std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() < seconds && wrong < 5) {
    used = 0;
    const size_t most = below(4) ? 1 + below(12) : 1 + below(140);
    BallArg x{words(most), 0}, y{words(most), 0};
    if (below(10) == 0) {
      y = x;
    }
    for (BallArg *a : {&x, &y}) {
      if (below(12) == 0) {
        *a = {nullptr, below(4) ? (int64_t)below(20) - 10 : (int64_t)rnd()};
      }
    }
    if (auto near = [](const BallArg &a) { return !a.words || std::abs((int64_t)a.words[1]) < 100000; }; near(x) && near(y)) {
      ++tried;
      wrong += !trials(x, y, "+-*/"[below(4)], stopped);
    }
    const int64_t bits = below(2) ? 1 + (int64_t)below(64 * most + 100) : 64 + (int64_t)below(200);
    const char op = "+-*"[below(3)];
    std::string why1, why2;
    uint64_t *a = nullptr, *b = nullptr;
    try {
      a = op == '*' ? raw::multiply(x, y, bits, nullptr) : raw::add(x, y, op == '-', bits, nullptr);
      if (!a) {
        ++longer;
        continue;
      }
    } catch (const Stopped &s) {
      why1 = s.why;
    }
    try {
      b = pack(op == '*' ? mulBalls(unpack(x), unpack(y), bits) : addBalls(unpack(x), unpack(y), bits, op == '-'), nullptr);
    } catch (const Stopped &s) {
      why2 = s.why;
    }
    ++cases;
    stops += !b;
    if (why1 != why2 || !a != !b || (a && !std::equal(a + 1, a + RawHead + a[3] + a[4], b + 1))) {
      ++wrong;
      printf("different: %c, %lld bits, limbs %llu and %llu: '%s' '%s'\n", op, (long long)bits, x.words ? x.words[3] : 0, y.words ? y.words[3] : 0,
             why1.c_str(), why2.c_str());
    }
  }
  printf("%zu cases, %zu of them stopped, %zu too long for raw.h: %zu different\n", cases, stops, longer, wrong);
  printf("%zu trials, %zu of them stopped\n", tried, stopped);
  return wrong != 0;
}
