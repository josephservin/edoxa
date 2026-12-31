// Errors and times of fixed.h against Arb. From edoxac/:  c++ -std=c++20 -O2 -Iruntime -I(flint) ../dokumentation/prototypes/quick_functions/test_fixed.cc -lflint -lgmp -Wl,-undefined,dynamic_lookup
#include <cstddef>
#include <cstdint>
#include <string>
#include "bigint.cc"
#include <chrono>
#include <cstdio>
#include <flint/arb.h>
#include "fixed.h"
namespace mid { Limb ExpT[3][32][Most], SinT[3][32][Most], CosT[3][32][Most], Log2T[Most+2], QuarterT[Most+2]; }
using mid::Limb;
using C=std::chrono::steady_clock;
template<class F> double us(F f){ f(); double best=1e18; for(int r=0;r<5;++r){ long n=0; auto a=C::now(); double d; do{ f(); ++n; d=std::chrono::duration<double,std::micro>(C::now()-a).count(); }while(d<3000); best=std::min(best,d/n);} return best; }
void get(Limb*z,arb_t x,size_t n){ // floor(x*2^(64n)), x in [0,1)
  arb_t y;arb_init(y);arb_mul_2exp_si(y,x,64*n); fmpz_t f;fmpz_init(f); arf_get_fmpz(f,arb_midref(y),ARF_RND_FLOOR); 
  if(fmpz_bits(f)>64*n){fmpz_one(f);fmpz_mul_2exp(f,f,64*n);fmpz_sub_ui(f,f,1);}
  for(size_t i=0;i<n;++i)z[i]=0; ulong t[200]={}; fmpz_get_ui_array(t,n,f); for(size_t i=0;i<n;++i)z[i]=t[i]; fmpz_clear(f);arb_clear(y);}
void put(arb_t x,const Limb*z,size_t n){ fmpz_t f;fmpz_init(f); fmpz_set_ui_array(f,(const ulong*)z,n); arb_set_fmpz(x,f); arb_mul_2exp_si(x,x,-(slong)(64*n)); fmpz_clear(f);}
int main(int argc,char**argv){
 const slong P=64*72+200; arb_t x,y,w; arb_init(x);arb_init(y);arb_init(w);
 for(int l=0;l<3;++l)for(int i=0;i<32;++i){ arb_set_ui(x,i);arb_mul_2exp_si(x,x,-5*(l+1)); arb_exp(y,x,P);arb_mul_2exp_si(y,y,-1);get(mid::ExpT[l][i],y,72);
  if(l==0&&i>=23)continue; }
 for(int l=0;l<3;++l)for(int i=0;i<32;++i){arb_set_ui(x,i);arb_mul_2exp_si(x,x,-5*(l+1)); arb_sin(y,x,P);get(mid::SinT[l][i],y,72);arb_cos(y,x,P);get(mid::CosT[l][i],y,72);}
 arb_const_log2(x,P); 
 // errors, in units
 flint_rand_t R; flint_rand_init(R);
 // e^(1/32..): tables hold e^t/2, product of l tables is e^t/2^l
 for(int L=2;L<=3;++L)for(int sh=0;sh<2;++sh)for(int fw=0;fw<2;++fw)for(int ro=0;ro<2;++ro){ mid::Levels=L; mid::ShortUpTo=sh?24:0; mid::Fewer=fw; mid::Root=ro; double we=0,ws=0,wc=0;
  for(size_t n=5;n<=72;n+=n<20?1:13)for(int k=0;k<60;++k){ Limb T[72],z[72],s[72],c[72]; for(size_t i=0;i<n;++i)T[i]=k%5==1?~(Limb)0:k%5==2?0:n_randlimb(R); T[n-1]=(T[n-1]>>5)|(Limb)(n_randlimb(R)%22)<<59;
   put(x,T,n); arb_exp(y,x,P); arb_mul_2exp_si(y,y,-L); mid::expPart(z,T,n); put(w,z,n); arb_sub(w,w,y,P); arb_mul_2exp_si(w,w,64*n); we=std::max(we,fabs(arf_get_d(arb_midref(w),ARF_RND_NEAR)));
   mid::trigPart(s,c,T,n); arb_sin(y,x,P);put(w,s,n);arb_sub(w,w,y,P); arb_mul_2exp_si(w,w,64*n); ws=std::max(ws,fabs(arf_get_d(arb_midref(w),ARF_RND_NEAR)));
   arb_cos(y,x,P);put(w,c,n);arb_sub(w,w,y,P); arb_mul_2exp_si(w,w,64*n); wc=std::max(wc,fabs(arf_get_d(arb_midref(w),ARF_RND_NEAR))); }
  printf("levels %d short %d fewer %d root %d: largest error exp %.3g sin %.3g cos %.3g\n",L,sh,fw,ro,we,ws,wc); }
 if(argc>1) mid::Stretch=atof(argv[1]);
 printf("%6s %5s | %7s | %7s %7s %7s %7s | %7s | %7s %7s %7s %7s\n","places","limbs","arb exp","10 bit","15 bit","+short","+fewer","arb s+c","15 bit","+short","+fewer","root");
 for(int D:{80,100,200,300,500,700,1000,1300}){ size_t n=((size_t)(D*3.32193)+30+40+63)/64; slong p=D*3.32193+30; Limb T[72],z[72],s[72],c[72]; for(size_t i=0;i<n;++i)T[i]=n_randlimb(R); T[n-1]>>=1; put(x,T,n);
  double v[10]; int q=0; auto set=[&](int l,int sh,int f,int r){mid::Levels=l;mid::ShortUpTo=sh?24:0;mid::Fewer=f;mid::Root=r;};
  double ae=us([&]{arb_exp(y,x,p);}),as=us([&]{arb_sin_cos(y,w,x,p);});
  int o[4][3]={{2,0,0},{3,0,0},{3,1,0},{3,1,1}}; for(auto&a:o){set(a[0],a[1],a[2],0); v[q++]=us([&]{mid::expPart(z,T,n);});}
  int o2[4][3]={{0,0,0},{1,0,0},{1,1,0},{1,1,1}}; for(auto&a:o2){set(3,a[0],a[1],a[2]); v[q++]=us([&]{mid::trigPart(s,c,T,n);});}
  printf("%6d %5zu | %7.2f | %7.2f %7.2f %7.2f %7.2f | %7.2f | %7.2f %7.2f %7.2f %7.2f\n",D,n,ae,v[0],v[1],v[2],v[3],as,v[4],v[5],v[6],v[7]); }
}
