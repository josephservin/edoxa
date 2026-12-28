#include <gmp.h>
#include <stdio.h>
#include <time.h>
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e6+t.tv_nsec/1e3;}
int main(){int D[]={40,640,2100,21000,84000},K[]={1000000,200000,50000,5000,1000};for(int i=0;i<5;i++){mpz_t a,b,c,d;mpz_inits(a,b,c,d,0);mpz_ui_pow_ui(a,3,D[i]);mpz_ui_pow_ui(b,7,D[i]*1000/1771);
double t=now();for(int k=0;k<K[i];k++)mpz_mul(c,a,b);double u=now();for(int k=0;k<K[i];k++)mpz_tdiv_q(d,c,b);double v=now();
printf("%zu bits: mul %.4f us, div %.4f us\n",mpz_sizeinbase(a,2),(u-t)/K[i],(v-u)/K[i]);}}
