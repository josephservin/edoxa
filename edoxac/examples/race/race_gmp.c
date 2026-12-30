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
  } else {
    orbit(r, n);
  }
  t = now() - t;
  printf("%.3f %zu bits, %lu mod 1000000007\n", t, mpz_sizeinbase(r, 2), mpz_fdiv_ui(r, 1000000007));
}
