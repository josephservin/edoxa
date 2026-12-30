// The runner iRRAM of race.py; see race.edoxa
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iRRAM/lib.h>
#include <string>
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
static std::string run() {
  if (Case == "logistic_real") {
    return swrite(orbit(N), 27); // 20 places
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
