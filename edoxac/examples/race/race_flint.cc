// The runner FLINT of race.py; see race.edoxa. Real numbers are those of Arb: the precision is doubled from 64 bits until the error is small enough.
// Whole numbers are fmpz
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <flint/arb.h>
#include <flint/fmpz.h>
#include <string>
#include <vector>
struct A {
  arb_t v;
  A() { arb_init(v); }
  A(const A &o) {
    arb_init(v);
    arb_set(v, o.v);
  }
  A(A &&o) {
    arb_init(v);
    arb_swap(v, o.v);
  }
  A &operator=(A &&o) {
    arb_swap(v, o.v);
    return *this;
  }
  ~A() { arb_clear(v); }
  operator arb_ptr() { return v; }
  operator arb_srcptr() const { return v; }
};
struct F {
  fmpz_t v;
  F() { fmpz_init(v); }
  ~F() { fmpz_clear(v); }
  operator fmpz *() { return v; }
};
struct More {};
static slong p;
static int steps(int n) {
  int k = 1;
  for (; n; n /= 2) {
    ++k;
  }
  return k;
}
static void ackr(arb_t r, int m, const arb_t n) { // r may be n
  if (!m) {
    arb_add_ui(r, n, 1, p);
    return;
  }
  // zero, by a test between 1/4 and 3/4
  static A quarter, three;
  static bool ready = false;
  if (!ready) {
    ready = true;
    arb_set_ui(quarter, 1);
    arb_mul_2exp_si(quarter, quarter, -2);
    arb_set_ui(three, 3);
    arb_mul_2exp_si(three, three, -2);
  }
  A k;
  if (arb_lt(n, three)) {
    arb_set_ui(k, 1);
  } else if (arb_gt(n, quarter)) {
    arb_sub_ui(k, n, 1, p);
    ackr(k, m, k);
  } else {
    throw More();
  }
  ackr(r, m - 1, k);
}
static void bell(arb_t r, const arb_t x) {
  arb_mul(r, x, x, p);
  arb_neg(r, r);
  arb_exp(r, r, p);
}
static std::vector<A> sorted(std::vector<A> x) {
  if (x.size() < 2) {
    return x;
  }
  std::vector<A> a, b, r;
  for (size_t i = 0; i < x.size(); ++i) {
    (i % 2 ? b : a).push_back(std::move(x[i]));
  }
  a = sorted(std::move(a));
  b = sorted(std::move(b));
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    if (arb_lt(a[i], b[j])) {
      r.push_back(std::move(a[i++]));
    } else if (arb_gt(a[i], b[j])) {
      r.push_back(std::move(b[j++]));
    } else {
      throw More();
    }
  }
  for (; i < a.size(); ++i) {
    r.push_back(std::move(a[i]));
  }
  for (; j < b.size(); ++j) {
    r.push_back(std::move(b[j]));
  }
  return r;
}
static void real(const std::string &c, int n, arb_t x) {
  A y, z, w;
  if (c == "logistic_real") {
    arb_set_ui(x, 43);
    arb_mul_2exp_si(x, x, -6);
    for (int i = 0; i < n; ++i) {
      arb_sub_ui(y, x, 1, p);
      arb_neg(y, y);
      arb_mul(x, x, y, p);
      arb_mul_2exp_si(x, x, 2);
    }
  } else if (c == "harmonic_real") {
    arb_zero(x);
    for (; n; --n) {
      arb_set_ui(y, 1);
      arb_div_ui(y, y, n, p);
      arb_add(x, x, y, p);
    }
  } else if (c == "roots_real") {
    arb_one(x);
    for (int i = 1; i <= n; ++i) {
      arb_add_ui(x, x, i, p);
      arb_sqrt(x, x, p);
    }
  } else if (c == "muller_real") {
    arb_set_ui(y, 4);
    arb_set_ui(x, 17);
    arb_mul_2exp_si(x, x, -2);
    for (; n; --n) {
      arb_ui_div(z, 1500, y, p);
      arb_sub_ui(z, z, 815, p);
      arb_neg(z, z);
      arb_div(z, z, x, p);
      arb_sub_ui(z, z, 108, p);
      arb_neg(z, z);
      arb_swap(y, x);
      arb_swap(x, z);
    }
  } else if (c == "newton_real") {
    arb_set_ui(x, 3);
    arb_mul_2exp_si(x, x, -1);
    for (int k = steps(n); k; --k) {
      arb_ui_div(y, 2, x, p);
      arb_add(x, x, y, p);
      arb_mul_2exp_si(x, x, -1);
    }
  } else if (c == "mean_real") {
    A a, b, t, d;
    arb_one(a);
    arb_set_ui(b, 1);
    arb_mul_2exp_si(b, b, -1);
    arb_sqrt(b, b, p);
    arb_set_ui(t, 1);
    arb_mul_2exp_si(t, t, -2);
    int e = 0;
    for (int k = steps(n); k; --k, ++e) {
      arb_add(y, a, b, p);
      arb_mul_2exp_si(y, y, -1);
      arb_sub(d, a, y, p);
      arb_mul(b, a, b, p);
      arb_sqrt(b, b, p);
      arb_mul(d, d, d, p);
      arb_mul_2exp_si(d, d, e);
      arb_sub(t, t, d, p);
      arb_swap(a, y);
    }
    arb_add(x, a, b, p);
    arb_mul(x, x, x, p);
    arb_mul_2exp_si(t, t, 2);
    arb_div(x, x, t, p);
  } else if (c == "simpson_real") {
    arb_zero(y);
    bell(x, y);
    for (int i = 1; i <= 2 * n; ++i) {
      arb_set_ui(y, i);
      arb_div_ui(y, y, 2 * n, p);
      bell(z, y);
      if (i < 2 * n) {
        arb_mul_2exp_si(z, z, i % 2 ? 2 : 1);
      }
      arb_add(x, x, z, p);
    }
    arb_div_ui(x, x, 6 * n, p);
  } else if (c == "hilbert_real") {
    std::vector<std::vector<A>> a(n, std::vector<A>(n + 1));
    for (int i = 0; i < n; ++i) {
      for (int j = 0; j < n; ++j) {
        arb_one(a[i][j]);
        arb_div_ui(a[i][j], a[i][j], i + j + 1, p);
      }
      arb_one(a[i][n]);
    }
    for (int k = 0; k < n; ++k) {
      for (int i = k + 1; i < n; ++i) {
        arb_div(y, a[i][k], a[k][k], p);
        for (int j = k + 1; j <= n; ++j) {
          arb_submul(a[i][j], y, a[k][j], p);
        }
      }
    }
    std::vector<A> s(n);
    arb_zero(x);
    for (int k = n - 1; k >= 0; --k) {
      arb_set(s[k], a[k][n]);
      for (int j = k + 1; j < n; ++j) {
        arb_submul(s[k], a[k][j], s[j], p);
      }
      arb_div(s[k], s[k], a[k][k], p);
      arb_add(x, x, s[k], p);
    }
  } else if (c == "sort_real") {
    std::vector<A> l(n);
    for (int i = 0; i < n; ++i) {
      arb_sqrt_ui(l[i], (ulong)((long)i * 7919 % n + 1), p);
    }
    l = sorted(std::move(l));
    arb_zero(x);
    for (int i = 0; i < n; ++i) {
      arb_div_ui(y, l[i], i + 1, p);
      arb_add(x, x, y, p);
    }
  } else if (c == "functions_real") {
    arb_sqrt_ui(x, 2, p);
    arb_sin(x, x, p);
    arb_exp(x, x, p);
    arb_sqrt_ui(y, 3, p);
    arb_atan(y, y, p);
    arb_add_ui(y, y, 1, p);
    arb_log(y, y, p);
    arb_add(x, x, y, p);
  } else {
    arb_set_ui(x, n);
    ackr(x, c == "ackermann2_real" ? 2 : 3, x);
  }
}
static void ack(fmpz_t r, int m, const fmpz_t n) {
  if (!m) {
    fmpz_add_ui(r, n, 1);
    return;
  }
  F k;
  if (fmpz_is_zero(n)) {
    fmpz_one(k);
  } else {
    fmpz_sub_ui(k, n, 1);
    ack(k, m, k);
  }
  ack(r, m - 1, k);
}
static void ack4(fmpz_t r, int n) {
  if (!n) {
    fmpz_set_ui(r, 13);
    return;
  }
  F k;
  ack4(k, n - 1);
  fmpz_set_ui(r, 5);
  for (; !fmpz_is_zero(k); fmpz_sub_ui(k, k, 1)) {
    fmpz_mul_ui(r, r, 2);
    fmpz_add_ui(r, r, 3);
  }
}
static void arctan(fmpz_t s, fmpz_t t, ulong q) {
  F u;
  fmpz_zero(s);
  for (ulong k = 1; !fmpz_is_zero(t); k += 2) {
    fmpz_fdiv_q_ui(u, t, k);
    if (k % 4 == 1) {
      fmpz_add(s, s, u);
    } else {
      fmpz_sub(s, s, u);
    }
    fmpz_fdiv_q_ui(t, t, q);
  }
}
static void whole(const std::string &c, int n, fmpz_t r) {
  F a, b;
  if (c == "ackermann3_whole") {
    fmpz_set_ui(r, n);
    ack(r, 3, r);
  } else if (c == "ackermann4_whole") {
    ack4(r, n);
  } else if (c == "logistic_whole") {
    fmpz_set_ui(r, 43);
    for (ulong k = 6; n; --n, k *= 2) {
      fmpz_one(a);
      fmpz_mul_2exp(a, a, k);
      fmpz_sub(a, a, r);
      fmpz_mul(r, r, a);
      fmpz_mul_2exp(r, r, 2);
    }
  } else if (c == "factorial_whole") {
    fmpz_one(r);
    for (; n; --n) {
      fmpz_mul_ui(r, r, n);
    }
  } else if (c == "fibonacci_whole") {
    fmpz_zero(r);
    fmpz_one(b);
    for (; n; --n) {
      fmpz_add(r, r, b);
      fmpz_swap(r, b);
    }
  } else if (c == "machin_whole") {
    F one, s;
    fmpz_ui_pow_ui(one, 10, n + 10);
    fmpz_fdiv_q_ui(a, one, 5);
    arctan(r, a, 25);
    fmpz_mul_ui(r, r, 4);
    fmpz_fdiv_q_ui(a, one, 239);
    arctan(s, a, 57121);
    fmpz_sub(r, r, s);
    fmpz_mul_ui(r, r, 4);
    fmpz_ui_pow_ui(a, 10, 10);
    fmpz_tdiv_q(r, r, a);
  } else if (c == "lucas_whole") {
    fmpz_one(a);
    fmpz_mul_2exp(a, a, n);
    fmpz_sub_ui(a, a, 1);
    fmpz_set_ui(r, 4);
    for (int k = n - 2; k > 0; --k) {
      fmpz_mul(r, r, r);
      fmpz_sub_ui(r, r, 2);
      fmpz_mod(r, r, a);
    }
  } else {
    ulong k = 0;
    fmpz_ui_pow_ui(a, 3, n);
    fmpz_one(b);
    fmpz_mul_2exp(b, b, 3 * (ulong)n / 2);
    for (; !fmpz_is_zero(b); ++k) {
      fmpz_mod(a, a, b);
      fmpz_swap(a, b);
    }
    fmpz_set_ui(r, k);
  }
}
int main(int, char **v) {
  const std::string c = v[1];
  const int n = atoi(v[2]);
  { // the first long numbers of a process set up the memory of FLINT, which takes 0.07 ms: not counted, and neither is iRRAM_initialize
    F f;
    fmpz_one(f);
    fmpz_mul_2exp(f, f, 100);
    A a;
    arb_sqrt_ui(a, 2, 300);
  }
  auto t = std::chrono::steady_clock::now();
  auto ms = [&] { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t).count(); };
  if (c.find("whole") != std::string::npos) {
    fmpz_t r;
    fmpz_init(r);
    whole(c, n, r);
    double d = ms();
    printf("%.3f %ld bits, %lu mod 1000000007\n", d, (long)fmpz_bits(r), fmpz_fdiv_ui(r, 1000000007));
    return 0;
  }
  const bool places = c == "newton_real" || c == "mean_real" || c == "functions_real";
  const long D = places ? n : c.find("ackermann") == 0 ? 5 : 20, bits = (long)(D * 3.32193) + 2;
  A x;
  for (p = 64;; p *= 2) {
    try {
      real(c, n, x);
    } catch (More) {
      continue;
    }
    if (arb_is_finite(x) && mag_cmp_2exp_si(arb_radref(x.v), -bits) <= 0) {
      break;
    }
  }
  char *s = arb_get_str(x, D + 8, ARB_STR_NO_RADIUS);
  double d = ms();
  printf("%.3f %s\n", d, s);
}
