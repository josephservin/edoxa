#include "quick.h"
#include <flint/arb.h>
#include <random>
#include <chrono>
#include <cstdio>
#include <cmath>
int main(){ std::mt19937_64 r(5); arb_t x,y,m; arb_init(x);arb_init(y);arb_init(m); long n=0,bad=0; double worst=0; auto set=[](arb_t v,unsigned __int128 w,long e,bool neg){fmpz_t z;fmpz_init(z);fmpz_set_ui(z,(ulong)(w>>64));fmpz_mul_2exp(z,z,64);fmpz_add_ui(z,z,(ulong)w);if(neg)fmpz_neg(z,z);arb_set_fmpz(v,z);arb_mul_2exp_si(v,v,e);};
 for(int q=0;q<400000;++q){ Ball128 a; int len=1+r()%120; a.m=((unsigned __int128)r()<<64|r())>>(128-len); a.e=(long)(r()%40)-20-len-(r()%4?0:r()%60); a.neg=r()&1; Ball128 z; int p=40+r()%73; if(!quick::exp(a,p,z))continue; ++n; set(x,a.m,a.e,a.neg); arb_exp(x,x,400); set(y,z.m,z.e,false); arb_sub(y,y,x,400); arb_mul_2exp_si(y,y,-z.e); double d=std::fabs(arf_get_d(arb_midref(y),ARF_RND_UP)); if(d>z.r)++bad; if(p==112&&d>worst)worst=d;}
 printf("%ld results, %ld outside of the ball\n",n,bad);
 Ball128 a{((unsigned __int128)1<<99)/3,0,-100,true},z; double best=1e9; for(int w=0;w<5;++w){auto t=std::chrono::steady_clock::now(); for(int i=0;i<200000;++i){quick::exp(a,96,z);a.m^=(uint64_t)z.m&1023;} best=std::min(best,std::chrono::duration<double,std::nano>(std::chrono::steady_clock::now()-t).count()/200000);} printf("one exp: %.0f ns, ball %u\n",best,z.r);}
