// c++ -std=c++20 -O2 test256.cc -lflint -lgmp && ./a.out     -DPLAIN: all terms with 256 bits
#include "quick256.h"
#include <chrono>
#include <cstdio>
#include <cmath>
#include <random>
#include <flint/arb.h>
using namespace quick256;
int main(){ std::mt19937_64 r(5); arb_t x,y,d; arb_init(x);arb_init(y);arb_init(d); fmpz_t z; fmpz_init(z);
 double worst=0; long n=0,bad=0; auto t0=std::chrono::steady_clock::now(); auto sec=[&](auto t){return std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();};
 while(sec(t0)<8){ uint64_t m[4]; int l=1+r()%4; for(int i=0;i<l;i++)m[i]=r(); if(r()%4==0)m[l-1]>>=r()%64; int64_t e=-(64*l)+(int64_t)(r()%30)-15-(r()%5?0:r()%200); bool neg=r()&1; Quad q; int64_t k;
  if(!quick256::exp(m,l,e,neg,q,k))continue; ++n; fmpz_set_ui_array(z,(const ulong*)m,l); if(neg)fmpz_neg(z,z); arb_set_fmpz(x,z); arb_mul_2exp_si(x,x,e); arb_exp(y,x,700); arb_mul_2exp_si(y,y,254-k); fmpz_set_ui_array(z,(const ulong*)q.v,4); arb_sub_fmpz(d,y,z,700); double v=arf_get_d(arb_midref(d),ARF_RND_NEAR); if(fabs(v)>worst)worst=fabs(v); bad+=fabs(v)>Error; }
 printf("%ld results, %ld outside, worst %.1f units of 2^-254\n",n,bad,worst);
 uint64_t a[512][4]; for(auto&v:a)for(auto&w:v)w=r(); uint64_t s=0; t0=std::chrono::steady_clock::now(); for(int j=0;j<4000;j++)for(auto&v:a){Quad q;int64_t k; s+=quick256::exp(v,4,-255,v[0]&1,q,k); s+=q.v[0];} printf("%.1f ns (%lu)\n",sec(t0)/2048000*1e9,(unsigned long)s);
 for(int p:{128,192,240}){arb_set_ui(x,1);arb_div_ui(x,x,3,p); t0=std::chrono::steady_clock::now(); for(int j=0;j<300000;j++)arb_exp(y,x,p); printf("arb %d bits %.0f ns\n",p,sec(t0)/300000*1e9);} }
