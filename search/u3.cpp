#include "s3.h"
int main(){ Par p; p.E[0]={2,16};p.E[1]={1,3}; for(int T=0;T<6;T++){ for(int t=0;t<8;t++){ Solver s; s.build(T,3200+t,p); printf("%s%d:",TN[T],t); for(auto&x:s.cn)printf(" %s",x.c_str()); puts("");} } }
