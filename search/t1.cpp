#include "s2.h"
int main(int c,char**v){ rng.seed(1); const int n0=2400;
  // natural P
  vector<pii> PD,PDH; auto add=[&](vector<pii>&P,int a,int b){P.push_back({a,b});P.push_back({b,a});};
  for(int a:{2,4,6}){add(PD,a,16-a);add(PD,a,54-a);} for(int a:{1,3,5,7}){add(PDH,a,16-a);add(PDH,a,54-a);} 
  int mode=atoi(v[1]);
  for(int e2=2;e2<=(mode?0:60);e2++)for(int e1=1;e1<e2;e1++){ Par p; for(int T:{D,DU})p.P[T]=PD; for(int T:{DH,DHU})p.P[T]=PDH; p.E[0]={2*e1,2*e2};p.E[1]={1,3}; int sc=0; string r; for(int t=0;t<8;t++){ auto q=p; q.P[DH].clear(); q.P[DH]=PDH; Solver s; s.build(DH,n0+t,p); s.req.clear(); s.need.clear(); bool ok=s.solveR(3000,5); sc+=ok; r+=ok?'1':(s.nodes>3000?'?':'0'); } if(sc) printf("E=(%d,%d) DH noreq %s\n",e1,e2,r.c_str()); }
}
