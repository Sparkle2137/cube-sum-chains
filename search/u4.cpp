#include "s4.h"
int main(int c,char**v){ rng.seed(atoi(v[1])); int M=atoi(v[2]); const int n0=3200; time_t t0=time(0); int TL=atoi(v[3]); int EM=atoi(v[4]); int nv=atoi(v[5]); ll L=1500;
  Par p; for(int T=0;T<6;T++)p.P[T]=poolT(T,M); int best=0; const vector<vector<int>> S={{91,614},{3,166},{15,274},{42,421}};
  while(time(0)-t0<TL){ p.E[0].clear();p.E[1].clear(); auto two=[&](int s){ while(1){int a=rng()%EM,b=s-a; if(b<0||b>EM||a==b)continue; return pii(2*min(a,b),2*max(a,b));} };
    for(int i=0;i<nv;i++){ int s=S[i%4][0]; if(S[i%4][1]<EM&&rng()%2) s=S[i%4][1]; p.E[0].push_back(two(s)); } p.E[1].push_back({1,3});
    string r; int sc=0; for(int T:{H,B,A,Z,C,U}){ r+=string(" ")+TN[T]+":"; for(int t=0;t<8;t++){ Solver s; s.build(T,n0+t,p); s.req.resize(s.virt?1:0); s.prep(); bool ok=false,ex=false; for(int i=0;i<4&&!ok&&!ex;i++) {ok=s.solve(L); if(!ok&&s.nodes<=L) ex=true;} r+=ok?'1':ex?'0':'?'; sc+=ok; } }
    if(sc>best){best=sc; printf("%d ",sc); for(auto e:p.E[0])printf("(%d,%d)",e.first/2,e.second/2); printf(" %s\n",r.c_str()); fflush(stdout);} }
}
