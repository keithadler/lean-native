#include <stdint.h>
#include <stdio.h>
uint64_t k_f(uint64_t),a_f(uint64_t);
int main(){uint64_t s=88172645463325252ull,bad=0,cnt=0;
#define T(x) {uint64_t v=(x);cnt++; if(k_f(v)!=a_f(v)){bad++;printf("differs %lu\n",v);}}
 for(uint64_t i=0;i<300000;i++)T(i);
 for(int b=20;b<48;b++)for(int i=0;i<300;i++){s^=s<<13;s^=s>>7;s^=s<<17;T((s>>(64-b))|1);T((s>>(64-b)));}
 for(int b=1;b<64;b++)for(int i=-2;i<3;i++)if(b<50||i==0)T((1ull<<b)+i);
 for(uint64_t r=65000;r<66100;r++)T(r*r);for(uint64_t r=1000001;r<1000301;r+=2){T(r*r);T(r*(r+2));}
 T(~0ull);T(~0ull-58);T(4294967291ull*4294967291ull);T(4294967295ull*4294967295ull);
 printf("inputs %lu differences %lu\n",cnt,bad);}
