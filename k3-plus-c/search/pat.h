#pragma once
#include "ham.h"
// pattern: period p, for pos residue r (mod p) two sums S[r][0..1]; pos u ~ neg u - s
struct Pat{int m,p; vector<array<int,2>> S; int strands; int wig;};
static const int CU[]={0,1,8,27,64,125,216};
static bool strandsok(int p,const vector<array<int,2>>&S,int&cnt,int&wig){ // neg residue n: list of (posres,s)
  vector<vector<pair<int,int>>> N(p); for(int r=0;r<p;r++)for(int k=0;k<2;k++)N[((r-S[r][k])%p+p)%p].push_back({r,S[r][k]});
  for(auto&x:N)if(x.size()!=2)return false;
  vector<char> vis(p,0); cnt=0;wig=0; for(int r0=0;r0<p;r0++)if(!vis[r0]){ long h=r0; int s=S[r0][0]; long mn=0; 
    // walk p->q via s, q->p' via other
    int r=r0; vector<long> hs; do{ vis[r]=1; hs.push_back(h); long q=h-s; int nq=((q%p)+p)%p; hs.push_back(q); auto&L=N[nq]; int e=(L[0].first==r&&L[0].second==s)?1:0; h=q+L[e].second; int r2=L[e].first; s=(S[r2][0]==L[e].second)?S[r2][1]:S[r2][0]; r=r2; if(hs.size()>4*(size_t)p)return false; }while(r!=r0);
    long d=h-r0; if(labs(d)!=p)return false; cnt++;
    size_t n=hs.size(); for(size_t i=0;i<n;i++)hs.push_back(hs[i]+d); for(size_t i=0;i<2*n;i++)for(size_t j=i+1;j<2*n;j++){long w=d>0?hs[i]-hs[j]:hs[j]-hs[i]; wig=max<long>(wig,w);} }
  return true;}
static bool findpat(int m,int p,int maxs,Rng&rng,Pat&P,long budget){ vector<int> C;for(int x:CU)if(x<=maxs)C.push_back(x); vector<array<int,2>> pr; for(size_t i=0;i<C.size();i++)for(size_t j=i+1;j<C.size();j++)pr.push_back({C[i],C[j]});
  vector<int> cnt(p,0); vector<array<int,2>> S(p); int target=2*p*m; int mn=1e9,mx=0; for(auto&x:pr){mn=min(mn,x[0]+x[1]);mx=max(mx,x[0]+x[1]);}
  long nodes=0; function<bool(int,int)> go=[&](int r,int sum)->bool{ if(++nodes>budget)return false; if(sum+mn*(p-r)>target||sum+mx*(p-r)<target)return false; if(r==p){int c,w; if(strandsok(p,S,c,w)){P={m,p,S,c,w};return true;}return false;}
    vector<int> o(pr.size());iota(o.begin(),o.end(),0);for(int i=o.size()-1;i>0;i--)swap(o[i],o[rng.r(i+1)]);
    for(int i:o){int a=((r-pr[i][0])%p+p)%p,b=((r-pr[i][1])%p+p)%p; cnt[a]++;cnt[b]++; if(cnt[a]<=2&&cnt[b]<=2){S[r]=pr[i]; if(go(r+1,sum+pr[i][0]+pr[i][1]))return true;} cnt[a]--;cnt[b]--; if(nodes>budget)return false;}
    return false;};
  return go(0,0);}
