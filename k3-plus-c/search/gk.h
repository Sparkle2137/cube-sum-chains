#pragma once
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std; typedef vector<int> VI; typedef vector<vector<char>> Mat;
struct KI{int half,sided,al,be,pun,diff,type;string nm;}; // type 0 real, 1 sL, 2 sR, 3 pair(0_L-0_R joined)
struct End{int v,s;}; static vector<KI> KS; static map<array<int,5>,int> KID; static vector<vector<End>> EL; static int kA,kH,kSL,kSR,kP; static int NR; // real kinds
static void initK(int punmask){ // punmask bit p allowed for pun value p (p=1,2,3)
 for(int h=0;h<2;h++)for(int p=0;p<4;p++)for(int al=0;al<2;al++)for(int be=0;be<2;be++){ if(p&&(h||!(punmask>>p&1)))continue; int d=al-be-(p&1)+(p>>1); if(abs(d)>1||(p==1&&be)||(p==2&&al))continue; KID[{h,1,al,be,p}]=KS.size(); KS.push_back({h,1,al,be,p,d,0,string(h?"H":"I")+char('0'+al)+char('0'+be)+(p?p==1?"L":p==2?"R":"C":"")});}
 kA=KS.size();KID[{0,0,0,0,0}]=kA;KS.push_back({0,0,0,0,0,0,0,"A"}); kH=KS.size();KID[{1,0,0,0,0}]=kH;KS.push_back({1,0,0,0,0,0,0,"H"}); NR=KS.size(); kSL=NR;kSR=NR+1;kP=NR+2; KS.push_back({0,1,0,0,0,0,1,"sL"});KS.push_back({0,1,0,0,0,0,2,"sR"});KS.push_back({0,1,0,0,0,0,3,"pr"});}
static int fl8(int x2){ return (x2>=0)?x2/16:-((-x2+15)/16);} static inline int m8(int x){return ((x%8)+8)%8;}
struct Piece{int kind,r2,s,cls,ca,cb;}; // ca,cb child integer indices
static vector<Piece> pieces(int k,int a,int b){ KI q=KS[k]; int A2=2*a+q.half,B2=2*b+q.half; vector<Piece> P; int AA[2]={A2,A2-2*q.al},BB[2]={B2,B2+2*q.be}; VI rs; if(q.half)rs={1,3,5,7};else rs={2,4,6};
 auto T=[&](int s,int r2,int h,int pun)->array<int,3>{int t=q.sided?1-s:0; int al1=fl8(AA[s]+r2)-fl8(AA[t]-r2),be1=fl8(BB[t]+r2)-fl8(BB[s]-r2); if(h){al1=fl8(AA[0]+8)-fl8(AA[t]+8);be1=fl8(BB[t]+8)-fl8(BB[0]+8);} if(al1<0||al1>1||be1<0||be1>1){printf("bad\n");exit(1);} auto it=KID.find({h,1,al1,be1,pun}); if(it==KID.end()){printf("nokind %s->%d%d%d\n",q.nm.c_str(),al1,be1,pun);exit(1);} return {it->second,h?fl8(AA[0]+8)-1:fl8(AA[s]+r2),h?fl8(BB[0]+8)-1:fl8(BB[s]-r2)};};
 for(int r2:rs)for(int s=0;s<(q.sided?2:1);s++){auto t=T(s,r2,0,0);P.push_back({t[0],r2,s,0,t[1],t[2]});}
 if(!q.half){ if(!q.sided){P.push_back({kA,0,0,0,fl8(A2),fl8(B2)});P.push_back({kH,0,0,4,fl8(A2+8)-1,fl8(B2+8)-1});} else {auto t=T(0,0,0,q.pun);P.push_back({t[0],0,0,0,t[1],t[2]}); t=T(0,0,1,0);P.push_back({t[0],0,0,4,t[1],t[2]});}}
 return P;}
// variants: puncture up to ms classes (r!=0). small: allow al=0 punctures only when valid -> valid for a>=0 always
static vector<vector<Piece>> variants(int k,int a,int b,int ms){ auto P=pieces(k,a,b); vector<vector<Piece>> V={P}; vector<pair<vector<Piece>,int>> cur={{P,0}};
 for(int d=0;d<ms;d++){ vector<pair<vector<Piece>,int>> nx; for(auto&[Q,st]:cur)for(int i=st;i<(int)P.size();i++){ if(!P[i].r2)continue; KI q=KS[P[i].kind]; for(int p=1;p<4;p++){ auto it=KID.find({0,1,q.al,q.be,p}); if(it==KID.end())continue; auto R=Q;R[i].kind=it->second; auto S=[&](int kd){Piece x=P[i];x.kind=kd;return x;}; if(p==1)R.push_back(S(kSL)); if(p==2)R.push_back(S(kSR)); if(p==3){auto R2=R;R2.push_back(S(kP));nx.push_back({R2,i+1}); R.push_back(S(kSL));R.push_back(S(kSR));} nx.push_back({R,i+1});} }
   for(auto&x:nx)V.push_back(x.first); cur=nx;}
 stable_sort(V.begin(),V.end(),[](auto&x,auto&y){return x.size()<y.size();}); return V;}
static void initE(const VI&I,const VI&H){ EL.assign(KS.size(),{}); for(int k=0;k<NR;k++){auto&q=KS[k]; auto&V=q.half?H:I; for(int s=0;s<(q.sided?2:1);s++)for(int v:V){ if(v==0&&!q.half&&(q.pun>>s&1))continue; if(q.diff==1&&s==1)continue; if(q.diff==-1&&s==0)continue; EL[k].push_back({v,s});}} EL[kSL]={{0,0}};EL[kSR]={{0,1}};EL[kP]={{0,0},{0,1}};}
static void readE(const char*fn){ VI I,H; ifstream f(fn); string l; getline(f,l); {stringstream s(l);double x;while(s>>x)I.push_back((int)lround(2*x));} getline(f,l); {stringstream s(l);double x;while(s>>x)H.push_back((int)lround(2*x));} initE(I,H);}
static bool validpair(int k,int i,int j){ if(i==j)return false; auto&q=KS[k]; return !(q.sided&&q.diff==0&&EL[k][i].s==EL[k][j].s);}
typedef vector<VI> Adj; static vector<VI> PSELF={{0}},PPAIR={{1},{0}};
// get adjacency for piece via functor
template<class GA> static bool solveR(int k,const vector<Piece>&P,GA ga,Mat&ok,const Mat*want,int oi=-1,int oj=-1,vector<array<int,3>>*trace=nullptr){ int n=P.size(); bool sided=KS[k].sided; VI off(n+1,0); for(int c=0;c<n;c++)off[c+1]=off[c]+EL[P[c].kind].size(); int T=off[n]; VI val(T),sd(T),cl(T); vector<const VI*> ad(T);
 for(int c=0;c<n;c++){ int kd=P[c].kind; const Adj&A=kd<NR?ga(P[c]):kd==kP?PPAIR:PSELF; for(size_t i=0;i<EL[kd].size();i++){auto e=EL[kd][i]; int x=off[c]+i; cl[x]=c; if(P[c].r2==0){val[x]=8*e.v;sd[x]=e.s;} else if(e.s==0){val[x]=8*e.v+P[c].r2;sd[x]=P[c].s;} else {val[x]=8*e.v-P[c].r2;sd[x]=1-P[c].s;} if(!sided)sd[x]=0; ad[x]=&A[i];}}
 unordered_map<int,VI> by; for(int x=0;x<T;x++)if(!ad[x]->empty())by[val[x]*2+sd[x]].push_back(x);
 vector<VI> J(T); for(int x=0;x<T;x++)for(int j=0;j<13;j++){auto it=by.find((2*j*j*j-val[x])*2+(sided?1-sd[x]:0)); if(it!=by.end())for(int y:it->second)if(cl[x]!=cl[y])J[x].push_back(y);}
 int K=EL[k].size(); unordered_map<int,int> endid; for(int i=0;i<K;i++)endid[EL[k][i].v*2+EL[k][i].s]=i; VI tid(T,-1); for(int x=0;x<T;x++){auto it=endid.find(val[x]*2+sd[x]);if(it!=endid.end())tid[x]=it->second;}
 int N=1<<n; vector<char> R((size_t)N*T);
 for(int x0=0;x0<T;x0++)if(tid[x0]>=0&&(oi<0||tid[x0]==oi)){ if(want){bool any=false; int i=tid[x0]; for(int j=0;j<K;j++)if((*want)[i][j]&&!ok[i][j]&&!ok[j][i])any=true; if(!any)continue;}
   fill(R.begin(),R.end(),0); vector<VI> L(N); map<pair<int,int>,pair<int,int>> par; int c0=cl[x0]; for(int j:*ad[x0]){L[1<<c0].push_back(off[c0]+j); if(trace)par[{1<<c0,off[c0]+j}]={-1,x0};}
   for(int m=0;m<N;m++)for(size_t q=0;q<L[m].size();q++){int e=L[m][q]; for(int y:J[e]){int c=cl[y]; if(m>>c&1)continue; int m2=m|1<<c; char*r=&R[(size_t)m2*T]; if(r[y]&2)continue; r[y]|=2; for(int j:*ad[y]){int z=off[c]+j; if(!(r[z]&1)){r[z]|=1;L[m2].push_back(z); if(trace)par[{m2,z}]={e,y};}}}}
   for(int e:L[N-1])if(tid[e]>=0){ok[tid[x0]][tid[e]]=1; if(trace&&tid[e]==oj){ int m=N-1,z=e; while(1){auto [pe,y]=par[{m,z}]; trace->push_back({cl[z],y-off[cl[z]],z-off[cl[z]]}); if(pe<0)break; m&=~(1<<cl[z]); z=pe;} reverse(trace->begin(),trace->end()); return true;}}
 } return false;}
template<class Fn> static void par(int n,Fn f){ atomic<int> nx(0); vector<thread> th; for(int t=0;t<4;t++)th.emplace_back([&]{int j;while((j=nx++)<n)f(j);}); for(auto&t:th)t.join();}
