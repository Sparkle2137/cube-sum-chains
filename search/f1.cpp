#include "common.h"
int cnt(const Fam&F,int T){int s=0;for(int i=0;i<MX;i++)s+=F.f[T][i].count();return s;}
int main(int c,char**v){ M=atoi(v[1]); int ms=atoi(v[2]); Fam F=fullFam(); mkTB(ms); int lim=5;
  for(int it=0;it<30;it++){ Fam G=transp(F); Fam N=F; vector<pair<int,int>> jobs; for(int T=0;T<lim;T++)for(int a=0;a<=M;a++) if(F.f[T][a].any()) jobs.push_back({T,a}); atomic<size_t> J{0}; vector<thread> th; for(int w=0;w<4;w++) th.emplace_back([&]{ size_t j; while((j=J++)<jobs.size()){ auto [T,a]=jobs[j]; for(int t:{4,3,5,2,6,1,7,0}) if(N.f[T][a].any()) N.f[T][a]=outs(T,t,a,F,G,N.f[T][a]); } }); for(auto&x:th)x.join(); bool same=true; for(int T=0;T<lim;T++){ if(cnt(N,T)!=cnt(F,T)) same=false; printf("%c:%d ",TN[T],cnt(N,T)); } puts(""); fflush(stdout); F=N; if(same) break; }
  FILE*f=fopen(v[3],"w"); for(int T=0;T<NT;T++)for(int a=0;a<=M;a++)for(int b=0;b<=M;b++) if(F.f[T][a][b]) fprintf(f,"%c %d %d\n",TN[T],a,b); fclose(f); }
