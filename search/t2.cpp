#include "s2.h"
int main(int c,char**v){ const int n0=2400; int T=atoi(v[1]),t=atoi(v[2]);
  vector<pii> PD,PDH; auto add=[&](vector<pii>&P,int a,int b){P.push_back({a,b});P.push_back({b,a});};
  for(int a:{2,4,6}){add(PD,a,16-a);add(PD,a,54-a);} for(int a:{1,3,5,7}){add(PDH,a,16-a);add(PDH,a,54-a);} 
  Par p; for(int T:{D,DU})p.P[T]=PD; for(int T:{DH,DHU})p.P[T]=PDH; p.E[0]={2,4};p.E[1]={1,3}; Solver s; s.build(T,n0+t,p); s.prep();
  for(size_t i=0;i<s.V.size();i++) if(s.V[i].second!=1){ printf("%s (",s.vs(i).c_str()); set<string> S; for(int k:s.at[i])S.insert(s.cn[s.cuts[k].c]); for(auto&x:S)printf("%s ",x.c_str()); printf("): "); for(int j:s.adj[i]) printf("%s ",s.vs(j).c_str()); puts(""); } }
