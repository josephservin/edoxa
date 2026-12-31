#include <flint/arb.h>
#include <cstdio>
static void put(const arb_t v,int bits){ arb_t t; arb_init(t); arb_mul_2exp_si(t,v,bits); arf_t f; arf_init(f); fmpz_t z,h; fmpz_init(z); fmpz_init(h); arf_get_fmpz(z,arb_midref(t),ARF_RND_FLOOR); fmpz_fdiv_q_2exp(h,z,64); printf("W(0x%lx, 0x%lx), ",fmpz_get_ui(h),(fmpz_fdiv_r_2exp(z,z,64),fmpz_get_ui(z))); }
int main(){ arb_t a; arb_init(a); auto e=[&](int i,int d){arb_set_ui(a,i);arb_div_ui(a,a,d,400);arb_exp(a,a,400);};
 puts("#define W(a, b) ((unsigned __int128)(a) << 64 | (b))"); printf("static const unsigned __int128 Exp32[24] = {"); for(int i=0;i<24;++i){e(i,32);put(a,127);if(i==22)puts("");} puts("};");
 printf("static const unsigned __int128 Exp1024[32] = {"); for(int i=0;i<32;++i){e(i,1024);put(a,127);} puts("};");
 printf("static const unsigned __int128 Factorials[12] = {0, 0, "); for(int i=2;i<12;++i){arb_fac_ui(a,i,400);arb_inv(a,a,400);put(a,128);} puts("};");
 arb_const_log2(a,400); fmpz_t z; fmpz_init(z); arb_mul_2exp_si(a,a,192); arf_get_fmpz(z,arb_midref(a),ARF_RND_FLOOR); printf("static const uint64_t Log2[3] = {"); for(int i=0;i<3;++i){fmpz_t r;fmpz_init(r);fmpz_fdiv_r_2exp(r,z,64);printf("0x%lx, ",fmpz_get_ui(r));fmpz_fdiv_q_2exp(z,z,64);} puts("};"); }
