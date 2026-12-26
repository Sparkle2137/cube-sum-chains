#include "common.h"
mt19937_64 rng; int LIM=NT;
int cnt(const Fam&F,int T){int s=0;for(int i=0;i<MX;i++)s+=F.f[T][i].count();return s;}
int tot(const Fam&F){int s=0;for(int T=0;T<NT;T++)s+=cnt(F,T);return s;}
bool alive(const Fam&F){for(int T=0;T<NT;T++)if(!cnt(F,T))return false;return true;}
bool symT(int T){return T==Z||T==U||T==A||T==H||T==B;}
Fam fixp(Fam F){ while(1){ Fam G=transp(F); Fam N=F; vector<pair<int,int>> jobs; for(int T=0;T<NT;T++)for(int a=0;a<=M;a++) if(F.f[T][a].any()) jobs.push_back({T,a}); atomic<size_t> J{0}; vector<thread> th; for(int w=0;w<1;w++) th.emplace_back([&]{ size_t j; while((j=J++)<jobs.size()){ auto [T,a]=jobs[j]; for(int t:{4,3,5,2,6,1,7,0}) if(N.f[T][a].any()) N.f[T][a]=outs(T,t,a,F,G,N.f[T][a]); } }); for(auto&x:th)x.join(); if(!alive(N)) return N; if(tot(N)==tot(F)) return N; F=N; } }
void save(const Fam&F,const char*fn){ FILE*f=fopen(fn,"w"); for(int T=0;T<NT;T++)for(int a=0;a<=M;a++)for(int b=0;b<=M;b++) if(F.f[T][a][b]) fprintf(f,"%c %d %d\n",TN[T],a,b); fclose(f);} 
int main(int c,char**v){ M=atoi(v[1]); rng.seed(atoi(v[2])); int TL=atoi(v[3]); mkTB(2); Fam F=fullFam(); time_t t0=time(0); F=fixp(F); printf("start %d alive %d\n",tot(F),alive(F)); for(int T=0;T<NT;T++)printf("%c:%d ",TN[T],cnt(F,T)); puts(""); fflush(stdout); if(!alive(F)) return 0; double frac=0.5; int fail=0;
  while(time(0)-t0<TL){ Fam N=F; int n=tot(F); int mode=rng()%3; if(mode==0){ // remove an endpoint value for a type
      int T=rng()%NT,a=rng()%(M+1); if(!F.f[T][a].any()&&T>=5) continue; for(int i=0;i<=M;i++){ N.f[T][i][a]=0; if(symT(T)||rng()%2) N.f[T][a][i]=0; } if(tot(N)==n) continue; }
    else { double fr=mode==1?frac:min(1.0,2.0/n); int rem=0; for(int T=0;T<NT;T++)for(int a=0;a<=M;a++)for(int b=0;b<=M;b++) if(N.f[T][a][b]&&(!symT(T)||a<=b)) if((rng()%1000000)<fr*1e6){ N.f[T][a][b]=0; if(symT(T))N.f[T][b][a]=0; rem++; } if(!rem) continue; }
    Fam R=fixp(N); if(alive(R)){ F=R; fail=0; frac=min(0.5,frac*1.5); } else { fail++; if(mode==1) frac=max(0.002,frac*0.8);} }
  printf("end %d frac %.3f: ",tot(F),frac); for(int T=0;T<NT;T++)printf("%c:%d ",TN[T],cnt(F,T)); puts(""); save(F,v[4]); }
