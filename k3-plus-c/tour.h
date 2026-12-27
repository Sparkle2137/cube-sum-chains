#pragma once
#include <bits/stdc++.h>
using namespace std;
struct WR{uint64_t s;WR(uint64_t x):s(x*0x9E3779B97F4A7C15ull+777){n();n();}inline uint64_t n(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}inline unsigned r(unsigned k){return ((n()>>32)*(uint64_t)k)>>32;}};
// element id: 2*idx+side, idx=(v2-lo)/2 , lo fixed = -A2 ; doubled values
struct Tour{ bool sided,cored;int half,lo,A2,al,be; int hi[2],lw[2]; vector<int> seq,pos; int M; int D; vector<uint8_t> cube; WR rng{1}; int S,T; // D dummy id
 vector<int> C2; vector<pair<int,int>> log; long revs=0,rnd=0,ok1=0,ok2=0;
 void init(int half_,bool sd,int al_,int be_,bool co,int a,int bmax,uint64_t seed){half=half_;sided=sd;al=al_;be=be_;cored=co;A2=2*a+half;lo=-A2;rng=WR(seed);lw[0]=-A2;lw[1]=-A2+2*al;int mx=2*(2*bmax+4)+8;ex.assign(2*((2*bmax+half+4-(-A2))/2+2)+1,0);cube.assign(mx+8,0);C2.clear();for(int j=0;2*j*j*j<mx;j++){cube[2*j*j*j]=1;C2.push_back(2*j*j*j);}D=2*((2*bmax+half+4-lo)/2+2);pos.assign(D+1,-1);}
 inline int val(int id)const{return lo+(id&~1);} inline int sid(int id)const{return id&1;} inline int mkid(int v,int s)const{return (v-lo)+s;}
 void setb(int b){hi[0]=2*b+half;hi[1]=sided?hi[0]+2*be:hi[0];}
 inline bool has(int v,int s)const{return v>=lw[s]&&v<=hi[s]&&!(cored&&v==0);}
 inline bool adj(int x,int y)const{ if(x==D)return y==S||y==T; if(y==D)return x==S||x==T; if(sided&&((x^y)&1)==0)return false; int t=val(x)+val(y); return t>=0&&cube[t];}
 inline int nb(int x,int*o)const{ if(x==D){o[0]=S;o[1]=T;return 2;} int n=0,v=val(x),s=sided?1-sid(x):0; int l=lw[s],h=hi[s]; for(int c:C2){int w=c-v; if(w>h)break; if(w<l||(cored&&w==0))continue; int id=mkid(w,s); if(id!=x)o[n++]=id;} if(x==S||x==T)o[n++]=D; return n;}
 static const int DM=26; vector<int> L; vector<int> dg; vector<int> F2; vector<int> wk; int smallv=40;
 inline bool isF(int x,int y)const{return x!=D&&y!=D&&(F2[2*x]==y||F2[2*x+1]==y);}
 inline bool okA(int x,int y)const{ if(!adj(x,y))return false; if(x==D||y==D)return true; const int*q=&L[x*DM];for(int i=0;i<dg[x];i++)if(q[i]==y)return true;return false;}
 void delE(int x,int y){for(int r=0;r<2;r++){int*q=&L[x*DM];for(int i=0;i<dg[x];i++)if(q[i]==y){q[i]=q[--dg[x]];break;}wk.push_back(x);swap(x,y);}}
 void force(int x,int y){ if(isF(x,y))return; for(int r=0;r<2;r++){ if(F2[2*x]<0)F2[2*x]=y;else F2[2*x+1]=y;wk.push_back(x);swap(x,y);} }
 vector<char> ex; inline bool big(int x)const{return !ex[x];}
 bool reduce(){ // forced edges and deleted edges, ends (|v|<=smallv) are left alone
  if(L.empty()){L.assign((D+1)*DM,-1);dg.assign(D+1,0);F2.assign(2*(D+1),-1);} fill(F2.begin(),F2.end(),-1); wk.clear(); int sS=S,sT=T;S=T=-5; for(int s=0;s<=(sided?1:0);s++)for(int v=lw[s];v<=hi[s];v+=2){if(cored&&v==0)continue;int id=mkid(v,s);dg[id]=nb(id,&L[id*DM]);if(dg[id]<=2)wk.push_back(id);} S=sS;T=sT;
  while(!wk.empty()){int x=wk.back();wk.pop_back(); if(!big(x))continue; if(dg[x]<2)return false; if(dg[x]==2){int p=L[x*DM],q=L[x*DM+1];force(x,p);force(x,q);} else if(F2[2*x+1]>=0){ for(int i=dg[x]-1;i>=0;i--){int y=L[x*DM+i];if(!isF(x,y))delE(x,y);} } }
  return true;}
 inline int nbA(int x,int*o)const{ if(x==D){o[0]=S;o[1]=T;return 2;} int n=dg[x];memcpy(o,&L[x*DM],n*sizeof(int)); if(x==S||x==T)o[n++]=D; return n;}
 inline int nx(int p)const{return p+1<M?p+1:0;} inline int pv(int p)const{return p?p-1:M-1;}
 void rev(int i,int j){ int len=j-i;if(len<0)len+=M;len++; log.push_back({i,j}); revs++; if(2*len>M){int ni=nx(j),nj=pv(i);i=ni;j=nj;len=M-len;} int*q=seq.data();int*ps=pos.data(); for(int k=len/2;k>0;k--){int a=q[i],b=q[j];q[i]=b;ps[b]=i;q[j]=a;ps[a]=j;if(++i==M)i=0;if(--j<0)j=M-1;}}
 // parity rule for a new bad joint (e,w); r = neighbour removed from D when D is in the joint
 inline bool par(int e,int w,int re,int rw)const{ if(!sided)return true; if(e!=D&&w!=D)return ((e^w)&1); if(((S^T)&1)==0)return true; int d=D,v=e==D?w:e,r=e==D?re:rw; int p=pos[d];int o=seq[nx(p)];if(o==r)o=seq[pv(p)]; return ((v^o)&1);}
 // fix bad joint between vertices x,y (adjacent in tour). returns false if gave up
 bool fix(int x,int y,vector<pair<int,int>>&bad,long lim){ int N1[64],N2[64]; for(long it=0;it<lim;it++){ if(okA(x,y))return true; if(seq[nx(pos[x])]!=y)swap(x,y); // y=succ x
   int px=pos[x]; auto isbad=[&](int a,int b){for(auto&e:bad)if((e.first==a&&e.second==b)||(e.first==b&&e.second==a))return true;return false;};
   // side 0: use N(x), z, w=succ z, reverse y..z -> joint (y,w). side 1: z in N(y), w=pred z, reverse z..x -> joint (x,w)
   int bz=-1,bs=0; // depth 1
   int n[2];int*NN[2]={N1,N2};n[0]=nbA(x,N1);n[1]=nbA(y,N2); 
   for(int s=0;s<2&&bz<0;s++)for(int i=0;i<n[s];i++){int z=NN[s][i];if(z==x||z==y)continue;int w=s==0?seq[nx(pos[z])]:seq[pv(pos[z])];if(w==(s==0?x:y))continue;if(okA(s==0?y:x,w)&&!(isF(z,w)||isbad(z,w))){bz=z;bs=s;break;}}
   auto apply=[&](int s,int z){ if(s==0)rev(pos[y],pos[z]);else rev(pos[z],pos[x]);};
   if(bz>=0){ok1++;apply(bs,bz);return true;}
   // depth 2
   int off=rng.r(n[0]+n[1]); bool done=false; for(int q=0;q<n[0]+n[1]&&!done;q++){int u=(q+off)%(n[0]+n[1]);int s=u>=n[0];int z=NN[s][s?u-n[0]:u];if(z==x||z==y)continue; int pz=pos[z];int w=s==0?seq[nx(pz)]:seq[pv(pz)];if(w==(s==0?x:y)||(isF(z,w)||isbad(z,w)))continue; int e=s==0?y:x; if(!par(e,w,s==0?x:y,z))continue; // after move: bad joint (e,w)
      // mirrored coordinates: define rel position r(v)= forward dist from x's side. s==0: tour: x|y ... z|w ... ; after: x z ... y w. segment SEG=[y..z] reversed
      // s==1: ... w|z ... x|y ; after: w x ... z y ; segment [z..x] reversed ; bad (w,x)
      int sa=s==0?pos[y]:pz, sb=s==0?pz:pos[x]; auto inseg=[&](int p){return sa<=sb?(p>=sa&&p<=sb):(p>=sa||p<=sb);};
      auto succ2=[&](int v)->int{ // successor in the new tour
        int p=pos[v]; if(inseg(p)){ if(p==sa)return seq[nx(sb)]; return seq[pv(p)]; } int r=nx(p); if(r==sa)return seq[sb]; return seq[r];};
      auto pred2=[&](int v)->int{int p=pos[v]; if(inseg(p)){ if(p==sb)return seq[pv(sa)]; return seq[nx(p)]; } int r=pv(p); if(r==sb)return seq[sa]; return seq[r];};
      // new bad joint in succ order: s==0: (y -> w); s==1: (w -> x)
      int X=s==0?y:w,Y=s==0?w:x; int N3[64]; for(int t=0;t<2&&!done;t++){int m=nbA(t==0?X:Y,N3);for(int i=0;i<m;i++){int z2=N3[i];if(z2==X||z2==Y)continue;int w2=t==0?succ2(z2):pred2(z2);if(w2==(t==0?X:Y))continue;if((z2==x&&w2==z)||(z2==z&&w2==x))/*new joint allowed to break*/{} if(!okA(t==0?Y:X,w2)||(isF(z2,w2)||isbad(z2,w2)))continue; apply(s,z); x=X;y=Y; if(seq[nx(pos[x])]!=y)swap(x,y),t=1-t; { if(t==0)rev(pos[y],pos[z2]);else rev(pos[z2],pos[x]); } done=true;break;}}
   }
   if(done)ok2++;if(done)return true;
   // random move
   rnd++; for(int tr=0;tr<50;tr++){int u=rng.r(n[0]+n[1]);int s=u>=n[0];int z=NN[s][s?u-n[0]:u];if(z==x||z==y)continue;int w=s==0?seq[nx(pos[z])]:seq[pv(pos[z])];if(w==(s==0?x:y)||(isF(z,w)||isbad(z,w)))continue;int e=s==0?y:x;if(!par(e,w,s==0?x:y,z))continue;apply(s,z);x=e;y=w;break;}
  } return false;}
 bool fixall(long lim){ // scan joints near dummy and given list
   vector<pair<int,int>> bad; for(int i=0;i<M;i++)if(!okA(seq[i],seq[nx(i)]))bad.push_back({seq[i],seq[nx(i)]}); return fixlist(bad,lim);}
 bool fixlist(vector<pair<int,int>> bad,long lim){ while(!bad.empty()){auto e=bad.back();bad.pop_back();int x=e.first,y=e.second; if(!fix(x,y,bad,lim))return false;} return true;}
 void insert(int id,int after){int p=pos[after];seq.insert(seq.begin()+p+1,id);M++;for(int i=p+1;i<M;i++)pos[seq[i]]=i;}
 // grow b by one: insert the new top vertices
 bool grow(int b,long lim){ setb(b); int N[64]; vector<pair<int,int>> bad; if(!sided){int id=mkid(hi[0],0);int m=nb(id,N),y=-1;int o=rng.r(m);for(int i=0;i<m;i++){int z=N[(i+o)%m];if(z!=id&&z!=D&&pos[z]>=0){y=z;break;}}if(y<0)y=seq[rng.r(M)];int w=seq[nx(pos[y])];insert(id,y);if(!adj(y,id))bad.push_back({y,id});if(!adj(id,w))bad.push_back({id,w});}
  else { int i0=mkid(hi[0],0),i1=mkid(hi[1],1); int m=nb(i1,N),u=-1,o=rng.r(m); for(int i=0;i<m;i++){int z=N[(i+o)%m];if(z!=i0&&z!=D&&pos[z]>=0&&seq[nx(pos[z])]!=D){u=z;break;}} if(u<0){do u=seq[rng.r(M)];while(u==D||sid(u)==1||seq[nx(pos[u])]==D);} int w=seq[nx(pos[u])]; insert(i1,u);insert(i0,i1); if(!adj(u,i1))bad.push_back({u,i1}); if(!adj(i1,i0))bad.push_back({i1,i0}); if(!adj(i0,w))bad.push_back({i0,w}); }
  if(!reduce())return false; return fixall(lim);}
 bool ends(int s,int t,long lim){ S=s;T=t; vector<pair<int,int>> bad; int p=pos[D]; int l=seq[pv(p)],r=seq[nx(p)]; if(!adj(l,D))bad.push_back({l,D}); if(!adj(D,r))bad.push_back({D,r}); return fixlist(bad,lim);}
 bool check()const{ for(int i=0;i<M;i++)if(!adj(seq[i],seq[nx(i)])||pos[seq[i]]!=i)return false; return true;}
};
