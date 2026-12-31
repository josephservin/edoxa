/* The runner GMP of race.py; see race.edoxa */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* r and n may be the same number */
static void ack(mpz_t r, int m, const mpz_t n) {
  if (m == 0) {
    mpz_add_ui(r, n, 1);
    return;
  }
  mpz_t k;
  mpz_init(k);
  if (mpz_sgn(n) == 0) {
    mpz_set_ui(k, 1);
  } else {
    mpz_sub_ui(k, n, 1);
    ack(k, m, k);
  }
  ack(r, m - 1, k);
  mpz_clear(k);
}
static void ack_4(mpz_t r, int n) {
  if (n == 0) {
    mpz_set_ui(r, 13);
    return;
  }
  mpz_t k;
  mpz_init(k);
  ack_4(k, n - 1);
  mpz_set_ui(r, 5);
  for (; mpz_sgn(k) != 0; mpz_sub_ui(k, k, 1)) {
    mpz_mul_ui(r, r, 2);
    mpz_add_ui(r, r, 3);
  }
  mpz_clear(k);
}
static void orbit(mpz_t p, int n) {
  mpz_t q;
  mpz_init(q);
  mpz_set_ui(p, 43);
  for (unsigned long k = 6; n > 0; --n, k *= 2) {
    mpz_set_ui(q, 1);
    mpz_mul_2exp(q, q, k);
    mpz_sub(q, q, p);
    mpz_mul(p, p, q);
    mpz_mul_2exp(p, p, 2);
  }
  mpz_clear(q);
}
static void factorial(mpz_t r, int n) {
  mpz_set_ui(r, 1);
  for (; n > 0; --n) {
    mpz_mul_ui(r, r, (unsigned long)n);
  }
}
static void fibonacci(mpz_t a, int n) {
  mpz_t b;
  mpz_set_ui(a, 0);
  mpz_init_set_ui(b, 1);
  for (; n > 0; --n) {
    mpz_add(a, a, b);
    mpz_swap(a, b);
  }
  mpz_clear(b);
}
/* s = t / 1 - t / (3 q) + t / (5 q^2) - ...; t is used up */
static void arctan_of(mpz_t s, mpz_t t, unsigned long q) {
  mpz_t u;
  mpz_init(u);
  mpz_set_ui(s, 0);
  for (unsigned long k = 1; mpz_sgn(t); k += 2) {
    mpz_fdiv_q_ui(u, t, k);
    if (k % 4 == 1) {
      mpz_add(s, s, u);
    } else {
      mpz_sub(s, s, u);
    }
    mpz_fdiv_q_ui(t, t, q);
  }
  mpz_clear(u);
}
static void machin(mpz_t r, int n) {
  mpz_t one, t, s;
  mpz_inits(one, t, s, NULL);
  mpz_ui_pow_ui(one, 10, (unsigned long)n + 10);
  mpz_fdiv_q_ui(t, one, 5);
  arctan_of(r, t, 25);
  mpz_mul_ui(r, r, 4);
  mpz_fdiv_q_ui(t, one, 239);
  arctan_of(s, t, 57121);
  mpz_sub(r, r, s);
  mpz_mul_ui(r, r, 4);
  mpz_ui_pow_ui(t, 10, 10);
  mpz_tdiv_q(r, r, t);
  mpz_clears(one, t, s, NULL);
}
static void lucas(mpz_t s, int n) {
  mpz_t m;
  mpz_init_set_ui(m, 1);
  mpz_mul_2exp(m, m, (unsigned long)n);
  mpz_sub_ui(m, m, 1);
  mpz_set_ui(s, 4);
  for (int k = n - 2; k > 0; --k) {
    mpz_mul(s, s, s);
    mpz_sub_ui(s, s, 2);
    mpz_mod(s, s, m);
  }
  mpz_clear(m);
}
static void euclid(mpz_t r, int n) {
  mpz_t a, b;
  unsigned long k = 0;
  mpz_init(a);
  mpz_init_set_ui(b, 1);
  mpz_ui_pow_ui(a, 3, (unsigned long)n);
  mpz_mul_2exp(b, b, 3 * (unsigned long)n / 2);
  for (; mpz_sgn(b); ++k) {
    mpz_mod(a, a, b);
    mpz_swap(a, b);
  }
  mpz_set_ui(r, k);
  mpz_clears(a, b, NULL);
}
static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

int main(int argc, char **argv) {
  if (argc != 3) {
    return 2;
  }
  int n = atoi(argv[2]);
  mpz_t r;
  mpz_init_set_ui(r, (unsigned long)n);
  double t = now();
  if (!strcmp(argv[1], "ackermann3_whole")) {
    ack(r, 3, r);
  } else if (!strcmp(argv[1], "ackermann4_whole")) {
    ack_4(r, n);
  } else if (!strcmp(argv[1], "logistic_whole")) {
    orbit(r, n);
  } else if (!strcmp(argv[1], "factorial_whole")) {
    factorial(r, n);
  } else if (!strcmp(argv[1], "fibonacci_whole")) {
    fibonacci(r, n);
  } else if (!strcmp(argv[1], "machin_whole")) {
    machin(r, n);
  } else if (!strcmp(argv[1], "lucas_whole")) {
    lucas(r, n);
  } else {
    euclid(r, n);
  }
  t = now() - t;
  printf("%.3f %zu bits, %lu mod 1000000007\n", t, mpz_sizeinbase(r, 2), mpz_fdiv_ui(r, 1000000007));
}
