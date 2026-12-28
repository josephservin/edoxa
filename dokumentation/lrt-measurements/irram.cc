#include <iRRAM/lib.h>
#include <chrono>
#include <cstring>
using namespace iRRAM;
static int op; static long N;
static std::string go(){ REAL x; long p;
  if(op==0){ x=REAL(43)/64; for(long i=0;i<N;i++) x=4*x*(1-x); p=-20; }
  else { p=-(long)(N*3.3219281)-1;
    x = op==1?sqrt(REAL(2)):op==2?exp(REAL(1)):op==3?log(REAL(2)):op==4?sin(REAL(1)):op==5?atan(REAL(1)/3):pi(); }
  DYADIC d=approx(x,(int)p); (void)d; return swrite(x, op==0?16:30); }
int main(int c,char**v){ op=atoi(v[1]); N=atol(v[2]); int a=1; iRRAM_initialize(a,v);
  auto t=std::chrono::steady_clock::now(); std::string r=iRRAM_exec(go);
  double ms=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-t).count();
  printf("%.4f %s\n",ms,r.c_str()); }
