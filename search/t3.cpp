#include "s2.h"
vector<pii> pool(int M2,int par){ vector<pii> r; for(int a=par?1:2;a<=M2;a+=2)for(int b=par?1:2;b<=M2;b+=2) if(isc2(a+b)&&!(a==b&&0)) r.push_back({a,b}); return r;}
int main(int c,char**v){ rng.seed(1); const int n0=8*atoi(v[2]); int M=2*atoi(v[1]);
  Par p; for(int T:{D,DU})p.P[T]=pool(M,0); for(int T:{DH,DHU})p.P[T]=pool(M,1); p.P[A]=p.P[D];p.P[H]=p.P[DH]; printf("pool %zu %zu\n",p.P[D].size(),p.P[DH].size());
  vector<pii> Es={{2,4},{2,6},{4,6},{2,16},{2,30},{6,26},{16,16+0}};
  for(auto E:Es){ if(E.first==E.second)continue; p.E[0]=E; p.E[1]={1,3}; for(int T:{D,DH,DU,DHU,A,H}){ printf("E(%d,%d) %s:",E.first/2,E.second/2,TN[T]); for(int t=0;t<8;t++){ Solver s; s.build(T,n0+t,p); s.req.clear(); if(s.virt) s.req.push_back({s.e1,0,s.e2,0}); s.need.clear(); if(s.virt){s.need[{s.e1,0}].push_back({s.e2,0});s.need[{s.e2,0}].push_back({s.e1,0});} bool ok=s.solveR(20000,20); printf("%c",ok?'1':(s.nodes>20000?'?':'0')); fflush(stdout);} puts(""); } }
}
