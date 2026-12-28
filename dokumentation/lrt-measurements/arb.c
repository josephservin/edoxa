#include <flint/arb.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e3+t.tv_nsec/1e6;}
int main(int c,char**v){int op=atoi(v[1]);long N=atol(v[2]);long e=op?(long)(N*3.3219281)+1:20;double a=now();arb_t x,y,z;arb_init(x);arb_init(y);arb_init(z);
 for(slong p=64;;p*=2){
 if(op==0){arb_set_si(x,43);arb_div_si(x,x,64,p);for(long i=0;i<N;i++){arb_mul_si(y,x,4,p);arb_sub_si(z,x,1,p);arb_neg(z,z);arb_mul(x,y,z,p);}}
 else{arb_set_si(x,op==1||op==3?2:1);if(op==1)arb_sqrt(x,x,p);if(op==2)arb_exp(x,x,p);if(op==3)arb_log(x,x,p);if(op==4)arb_sin(x,x,p);if(op==5){arb_div_si(x,x,3,p);arb_atan(x,x,p);}if(op==6)arb_const_pi(x,p);}
 if(mag_cmp_2exp_si(arb_radref(x),-e-1)<=0)break;}
 double ms=now()-a;char*s=arb_get_str(x,op?25:8,ARB_STR_NO_RADIUS);printf("%.4f %s\n",ms,s);}
