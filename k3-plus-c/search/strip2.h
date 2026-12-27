#pragma once
#include "strip.h"
// prune graph so that pumping lemma applies. pattern P for (negatives of side sn, positives of side sp). returns false if window ambiguous
struct Sys{const Pat*P;int sp,sn;};
static bool prune(G&g,const vector<Sys>&Y,int par,int T1,int T2,Solver*S=nullptr){ int N=g.v2.size(); vector<char> z(N,0); // 1 low, 2 high, 3 window full, 4 bottom-free,5 top-free
 for(int i=0;i<N;i++){int h=abs(g.v2[i]); z[i]=h<T1?1:h>T2?2:3;}
 for(auto&y:Y)for(int i=0;i<N;i++)if(z[i]==3){ int v=g.v2[i]; const Pat&P=*y.P; auto chk=[&](int nh){ if(nh<T1){if(z[i]==5)return false;z[i]=4;} if(nh>T2){if(z[i]==4)return false;z[i]=5;} return true;}; if(v>0&&g.sd[i]==y.sp){int r=((v-par)/2)%P.p; for(int s:P.S[r])if(!chk(v-2*s))return false;} else if(v<0&&g.sd[i]==y.sn){ int q=-v; int d=0; for(int s:{0,1,8,27,64,125,216}){int u=q+2*s; int r=((u-par)/2)%P.p; for(int t:P.S[r])if(t==s){d++; if(!chk(u))return false;}} if(d!=2){fprintf(stderr,"neg deg\n");exit(1);} } }
 auto lo=[&](int i){return z[i]==1||z[i]==4;}; auto hi=[&](int i){return z[i]==2||z[i]==5;};
 for(int i=0;i<N;i++){ vector<int> k; for(int j:g.adj[i]){ bool okk; if(lo(i)&&lo(j))okk=!(z[i]==4&&z[j]==4)||true; else if(hi(i)&&hi(j))okk=(g.v2[i]>0)!=(g.v2[j]>0); else okk=false; if(okk)k.push_back(j);} g.adj[i]=k; }
 return true;}
