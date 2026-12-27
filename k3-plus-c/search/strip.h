#pragma once
#include "pat.h"
// doubled coords. L=[-A2..B2], R=[-A2+2al .. B2+2be]; one-sided if !sided. patterns: P1 for negL/posR, P2 for negR/posL ; one-sided uses P1
static void force(Solver&S,const G&g,int s_pos,int s_neg,const Pat&P,int par,int T1,int T2){ // T1,T2 doubled heights
  for(int v=T1;v<=T2;v++)if(((v&1)==par)){int r=((v-par)/2)%P.p; int i=g.find(v,s_pos); if(i<0)continue; for(int s:P.S[r]){int q=v-2*s; if(q<T1||q>T2)continue; int j=g.find(-q,s_neg); if(j<0){fprintf(stderr,"window too big\n");exit(1);} auto add=[&](int a,int b){if(S.F[a][0]<0)S.F[a][0]=b;else if(S.F[a][1]<0)S.F[a][1]=b;else {fprintf(stderr,"deg3\n");exit(1);}};add(i,j);add(j,i);}}
  S.hasF=true;}
static bool goodpat(int m,int p,Rng&rng,Pat&best,int tries,int budget,int pen){ bool f=false; int bs=1e9; for(int t=0;t<tries;t++){Pat P; int mx=m<8?8:m<27?27:m<64?64:125; if(rng.r(3)==0)mx=m<8?27:m<27?64:125; if(!findpat(m,p,mx,rng,P,budget))continue; int ms=0;for(auto&x:P.S)ms=max(ms,max(x[0],x[1])); int sc=max(P.wig,ms)+pen*P.strands; if(sc<bs){bs=sc;best=P;f=true;}} return f;}
static int needW(const Pat&P){int ms=0;for(auto&x:P.S)ms=max(ms,max(x[0],x[1]));return max(P.wig,ms);}
