#include "s2.h"
vector<pii> pool(int M2,int par){ vector<pii> r; for(int a=par?1:2;a<=M2;a+=2)for(int b=par?1:2;b<=M2;b+=2) if(isc2(a+b)) r.push_back({a,b}); return r;}
int main(int c,char**v){ rng.seed(atoi(v[4])); const int n0=3200; int M=2*atoi(v[1]);
  Par p; for(int T:{D,DU})p.P[T]=pool(M,0); for(int T:{DH,DHU})p.P[T]=pool(M,1); p.P[A]=p.P[D];p.P[H]=p.P[DH]; p.E[0]={2,16}; p.E[1]={1,3};
  int T=atoi(v[2]),t=atoi(v[3]); Solver s; s.build(T,n0+t,p); s.req.clear(); s.need.clear(); if(s.virt){ s.req.push_back({s.e1,0,s.e2,0});s.need[{s.e1,0}].push_back({s.e2,0});s.need[{s.e2,0}].push_back({s.e1,0});} s.prep(); ll L=atoll(v[5]); time_t t0=time(0); while(time(0)-t0<50){ if(s.solve(L)){ printf("M=%d %s t=%d %s\n",M/2,TN[T],t,s.show().c_str()); return 0;} } printf("M=%d %s t=%d none\n",M/2,TN[T],t); }
