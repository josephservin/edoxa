// The runner iRRAM of race.py; see race.edoxa
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iRRAM/lib.h>
#include <string>
#include <vector>
using namespace iRRAM;

static std::string Case;
static int N;

static REAL ack(int m, const REAL &n) {
  if (m == 0) {
    return n + 1;
  }
  if (n < REAL(1) / 2) { // iRRAM decides this for all numbers but 1/2 itself
    return ack(m - 1, REAL(1));
  }
  return ack(m - 1, ack(m, n - 1));
}
static REAL orbit(int n) {
  REAL x = REAL(43) / 64;
  for (int i = 0; i < n; ++i) {
    x = 4 * x * (1 - x);
  }
  return x;
}
static REAL harmonic(int n) {
  REAL s = 0;
  for (; n > 0; --n) {
    s = s + 1 / REAL(n);
  }
  return s;
}
static REAL nested(int n) {
  REAL x = 1;
  for (int i = 1; i <= n; ++i) {
    x = sqrt(x + i);
  }
  return x;
}
static REAL muller(int n) {
  REAL x = 4, y = REAL(17) / 4;
  for (; n > 0; --n) {
    REAL z = 108 - (815 - 1500 / x) / y;
    x = y;
    y = z;
  }
  return y;
}
static int steps(int n) { // as many as the number has bits, and one
  int k = 1;
  for (; n; n /= 2) {
    ++k;
  }
  return k;
}
static REAL newton(int k) {
  REAL x = REAL(3) / 2;
  for (; k > 0; --k) {
    x = (x + 2 / x) / 2;
  }
  return x;
}
static REAL mean(int k) {
  REAL a = 1, b = sqrt(REAL(1) / 2), t = REAL(1) / 4, p = 1;
  for (; k > 0; --k) {
    REAL c = (a + b) / 2, d = a - c;
    b = sqrt(a * b);
    t = t - p * d * d;
    a = c;
    p = 2 * p;
  }
  return (a + b) * (a + b) / (4 * t);
}
static REAL bell(const REAL &x) { return exp(-(x * x)); }
static REAL simpson(int n) {
  REAL s = bell(REAL(0));
  for (int i = 1; i < 2 * n; ++i) {
    s = s + (i % 2 ? 4 : 2) * bell(REAL(i) / (2 * n));
  }
  return (s + bell(REAL(1))) / (6 * n);
}
static REAL hilbert(int n) {
  std::vector<std::vector<REAL>> a(n, std::vector<REAL>(n + 1));
  for (int i = 0; i < n; ++i) {
    for (int j = 0; j < n; ++j) {
      a[i][j] = 1 / REAL(i + j + 1);
    }
    a[i][n] = 1;
  }
  for (int k = 0; k < n; ++k) {
    for (int i = k + 1; i < n; ++i) {
      REAL f = a[i][k] / a[k][k];
      for (int j = k + 1; j <= n; ++j) {
        a[i][j] = a[i][j] - f * a[k][j];
      }
    }
  }
  std::vector<REAL> x(n);
  REAL sum = 0;
  for (int k = n - 1; k >= 0; --k) {
    REAL s = 0;
    for (int j = k + 1; j < n; ++j) {
      s = s + a[k][j] * x[j];
    }
    x[k] = (a[k][n] - s) / a[k][k];
  }
  for (int k = 0; k < n; ++k) {
    sum = sum + x[k];
  }
  return sum;
}
static std::vector<REAL> sorted(const std::vector<REAL> &x) {
  if (x.size() < 2) {
    return x;
  }
  std::vector<REAL> half[2], r;
  for (size_t i = 0; i < x.size(); ++i) {
    half[i % 2].push_back(x[i]);
  }
  std::vector<REAL> a = sorted(half[0]), b = sorted(half[1]);
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    r.push_back(a[i] < b[j] ? a[i++] : b[j++]); // no two are equal
  }
  r.insert(r.end(), a.begin() + i, a.end());
  r.insert(r.end(), b.begin() + j, b.end());
  return r;
}
static REAL sorting(int n) {
  std::vector<REAL> x;
  for (long i = 0; i < n; ++i) {
    x.push_back(sqrt(REAL((int)(i * 7919 % n + 1))));
  }
  x = sorted(x);
  REAL s = 0;
  for (int i = 0; i < n; ++i) {
    s = s + x[i] / (i + 1);
  }
  return s;
}
static std::string run() {
  const int Places20 = 28;
  if (Case == "logistic_real") {
    return swrite(orbit(N), Places20);
  } else if (Case == "harmonic_real") {
    return swrite(harmonic(N), Places20);
  } else if (Case == "roots_real") {
    return swrite(nested(N), Places20);
  } else if (Case == "muller_real") {
    return swrite(muller(N), Places20);
  } else if (Case == "hilbert_real") {
    return swrite(hilbert(N), Places20);
  } else if (Case == "sort_real") {
    return swrite(sorting(N), Places20);
  } else if (Case == "simpson_real") {
    return swrite(simpson(N), Places20);
  } else if (Case == "newton_real") {
    return swrite(newton(steps(N)), N + 8);
  } else if (Case == "mean_real") {
    return swrite(mean(steps(N)), N + 8);
  } else if (Case == "functions_real") {
    return swrite(exp(sin(sqrt(REAL(2)))) + log(1 + atan(sqrt(REAL(3)))), N + 8);
  }
  return swrite(ack(Case == "ackermann2_real" ? 2 : 3, REAL(N)), 12);
}

int main(int argc, char **argv) {
  if (argc != 3) {
    return 2;
  }
  Case = argv[1];
  N = atoi(argv[2]);
  int one = 1;
  iRRAM_initialize(one, argv);
  auto t = std::chrono::steady_clock::now();
  std::string s = iRRAM_exec(run);
  printf("%.3f %s\n", std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t).count(), s.c_str());
}
