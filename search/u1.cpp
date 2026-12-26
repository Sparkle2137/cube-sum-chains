#include "s3.h"
int main(int c,char**v){ rng.seed(atoi(v[1])); int M=atoi(v[2]); const int n0=3200; time_t t0=time(0); int TL=atoi(v[3]);
  Par p; for(int T=0;T<6;T++)p.P[T]=poolT(T,M);
  int EM=atoi(v[4]); map<string,int> seen;
  while(time(0)-t0<TL){ int a=rng()%EM,b=rng()%EM; if(a==b)continue; if(a>b)swap(a,b); p.E[0]={2*a,2*b}; int x=2*(rng()%EM)+1,y=2*(rng()%EM)+1; if(x==y) continue; p.E[1]={min(x,y),max(x,y)};
    // hardest: B with all Z comps : find t by count
    string r; int sc=0; for(int T:{B,A,H,Z,C,U}){ r+=string(" ")+TN[T]+":"; for(int t=0;t<8;t++){ Solver s; s.build(T,n0+t,p); s.req.resize(s.virt?1:0); s.prep(); bool ok=false; for(int i=0;i<6&&!ok;i++) {ok=s.solve(1500); if(!ok&&s.nodes<=1500) break;} r+=ok?'1':'0'; sc+=ok; } if(T==B&&sc<5) break; }
    if(sc>=5) {printf("%d E0=(%d,%d) E1=(%d/2,%d/2) %s\n",sc,a,b,p.E[1].first,p.E[1].second,r.c_str()); fflush(stdout);} }
}
