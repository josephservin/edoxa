// limbs.ll against runtime/mag.h and plain C++: right? and how fast?
#include "mag.h"
#include <chrono>
#include <cstdio>
#include <cstring>
#include <random>
using namespace mag;
extern "C" Limb addmul(Limb*,const Limb*,size_t,Limb); extern "C" Limb addn(Limb*,const Limb*,const Limb*,size_t);
__attribute__((noinline)) Limb plainMul(Limb*r,const Limb*a,size_t n,Limb y){Limb c=0;for(size_t i=0;i<n;i++){Wide p=(Wide)a[i]*y+r[i]+c;r[i]=(Limb)p;c=(Limb)(p>>64);}return c;}
__attribute__((noinline)) Limb plainAdd(Limb*r,const Limb*a,const Limb*b,size_t n){Limb c=0;for(size_t i=0;i<n;i++){Wide p=(Wide)a[i]+b[i]+c;r[i]=(Limb)p;c=(Limb)(p>>64);}return c;}
template<class F>double ns(F f,size_t n){using K=std::chrono::steady_clock;double b=1e99;for(int k=0;k<40;k++){auto s=K::now();for(int i=0;i<20000;i++)f();b=std::min(b,std::chrono::duration<double>(K::now()-s).count());}return b*1e9/20000/n;}
int main(){std::mt19937_64 R(3);long bad=0;Limb a[64],b[64],r[64],s[64];
 for(int k=0;k<2000000;k++){size_t n=4*(1+R()%8);for(size_t i=0;i<n;i++){a[i]=R()%3?R():0-(R()%2);b[i]=R()%3?R():0-(R()%2);r[i]=s[i]=b[i];}Limb y=R()%4?R():~0ull;
  Limb c=addmul(r,a,n/4,y),d=plainMul(s,a,n,y);bad+=c!=d||memcmp(r,s,8*n);c=addn(r,a,b,n/4);d=plainAdd(s,a,b,n);bad+=c!=d||memcmp(r,s,8*n);}
 printf("wrong: %ld of 4000000\n",bad);
 size_t n=40;volatile Limb v=0;
 printf("ns per limb, product: C++ %.3f, LLVM IR %.3f, assembly %.3f\n",ns([&]{v=v+plainMul(r,a,n,b[0]);},n),ns([&]{v=v+addmul(r,a,n/4,b[0]);},n),ns([&]{v=v+addMul(r,a,n,b[0]);},n));
 printf("ns per limb, sum:     C++ %.3f, LLVM IR %.3f, assembly %.3f\n",ns([&]{v=v+plainAdd(r,a,b,n);},n),ns([&]{v=v+addn(r,a,b,n/4);},n),ns([&]{v=v+addN(r,a,b,n);},n));}
