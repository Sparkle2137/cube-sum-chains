#include "s3.h"
int main(int c,char**v){ rng.seed(atoi(v[1])); int M=atoi(v[2]); const int n0=3200; time_t t0=time(0); int TL=atoi(v[3]); int EM=atoi(v[4]); ll L=atoll(v[5]); int T=atoi(v[6]);
  Par p; for(int T=0;T<6;T++)p.P[T]=poolT(T,M); p.E[1]={1,3}; map<string,int> cnt;
  while(time(0)-t0<TL){ int a=rng()%EM,b=rng()%EM; if(a==b)continue; if(a>b)swap(a,b); p.E[0]={2*a,2*b}; string r; for(int t=0;t<8;t++){ Solver s; s.build(T,n0+t,p); s.req.resize(s.virt?1:0); s.prep(); bool ok=false; bool ex=false; for(int i=0;i<4&&!ok&&!ex;i++) {ok=s.solve(L); if(!ok&&s.nodes<=L) ex=true;} r+=ok?'1':(ex?'0':'?'); } if(!cnt[r]++||r.find("1")!=string::npos&&count(r.begin(),r.end(),'1')>=4) printf("%s (%d,%d)\n",r.c_str(),a,b); }
  for(auto&q:cnt) printf("== %s %d\n",q.first.c_str(),q.second); }
