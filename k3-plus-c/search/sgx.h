#pragma once
#include "gk.h"
struct XR{uint64_t s;XR(uint64_t x):s(x*0x9E3779B97F4A7C15ull+99991){n();n();}uint64_t n(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}unsigned r(unsigned k){return ((n()>>32)*(uint64_t)k)>>32;}};
static const int BIG=44; // a>=BIG treated as main family
struct Key{int half,sided,al,be,pun,a; bool operator<(const Key&o)const{return tie(half,sided,al,be,pun,a)<tie(o.half,o.sided,o.al,o.be,o.pun,o.a);} bool operator==(const Key&o)const{return tie(half,sided,al,be,pun,a)==tie(o.half,o.sided,o.al,o.be,o.pun,o.a);} };
static string kn(const Key&k){ string s=k.sided?string(k.half?"H":"I")+char('0'+k.al)+char('0'+k.be):(k.half?"H":"A"); if(k.pun)s+="C"; return s+"@"+(k.a>=BIG?"*":to_string(k.a));}
// canonical: C at a=0 equals al=0 at a=-1 (needs al=0 or al=1 with only 0_L)
static vector<int> GE[2]; // values doubled int / half ; global element id = 2*idx+side
static int gid(int half,int v,int s){auto&V=GE[half];auto it=lower_bound(V.begin(),V.end(),v);if(it==V.end()||*it!=v)return -1;return 2*(it-V.begin())+s;}
typedef vector<VI> Rel; typedef map<Key,Rel> FamM;
static bool inset(const Key&k,int v,int s){ int A2=2*k.a+k.half-(s?2*k.al:0); if(k.a>=BIG)A2=2000; if(k.pun&&v==0)return false; return v>=-A2;}
static int diffk(const Key&k){return k.al-k.be;}
static bool vpair(const Key&k,int g1,int g2){ if(g1==g2)return false; int s1=g1&1,s2=g2&1; auto&V=GE[k.half]; if(!inset(k,V[g1/2],s1)||!inset(k,V[g2/2],s2))return false; if(!k.sided)return !s1&&!s2; int d=diffk(k); if(d==0)return s1!=s2; if(d==1)return !s1&&!s2; return s1&&s2;}
struct Cl{Piece q; const Rel*U,*C; Key ku,kc; uint32_t bU,bC;};
struct Prob{int n;vector<Cl> P;vector<int> val,sd,cl,gi,sbit;vector<VI> J;vector<map<int,int>> loc;};
static Prob mkprob(const Key&t,int a,int b,const FamM&F){ Prob p; int k=KID.at({t.half,t.sided,t.al,t.be,0}); auto P=pieces(k,a,b); bool sided=t.sided; int nb=P.size(); static const Rel none;
 auto fr=[&](const Key&x)->const Rel*{auto it=F.find(x);return it==F.end()?nullptr:&it->second;};
 auto add=[&](int v,int s,int c,int g,int bit){p.val.push_back(v);p.sd.push_back(sided?s:0);p.cl.push_back(c);p.gi.push_back(g);p.sbit.push_back(bit);};
 p.loc.resize(P.size()); vector<array<int,2>> sing(P.size(),{0,0});
 for(size_t c=0;c<P.size();c++){auto&q=P[c]; KI u=KS[q.kind]; Cl x; x.q=q; int ca=q.ca==248?1000:min(q.ca,BIG); x.ku={u.half,u.sided,u.al,u.be,0,ca}; if(!q.r2&&q.cls==0&&t.pun){ // target cored: class 0 cored
      if(ca==0&&u.al==0)x.ku={0,u.sided,0,u.be,0,-1}; else if(ca==0)x.ku={0,u.sided,0,u.be,0,-1}; else x.ku.pun=1; if(q.ca<0){fprintf(stderr,"pun a<0\n");exit(1);} }
   x.U=fr(x.ku); x.C=nullptr; x.bU=x.bC=1u<<c; if(q.r2||(q.cls==0&&u.sided&&!t.pun)){ bool zl=q.ca>=0,zr=q.ca-u.al>=0; if(zl||zr){ if(ca==0)x.kc={0,1,0,u.be,0,-1}; else x.kc={0,1,u.al,u.be,1,ca}; x.C=fr(x.kc); if(zl){sing[c][0]=nb;x.bU|=1u<<nb++;} if(zr){sing[c][1]=nb;x.bU|=1u<<nb++;} } }
   p.P.push_back(x); for(size_t i=0;i<GE[u.half].size();i++)for(int s=0;s<(u.sided?2:1);s++){int g=2*i+s; bool any=(x.U&&!(*x.U)[g].empty())||(x.C&&!(*x.C)[g].empty()); if(!any)continue; int v=GE[u.half][i]; p.loc[c][g]=p.val.size(); if(q.r2==0)add(8*v,s,c,g,-1); else if(s==0)add(8*v+q.r2,q.s,c,g,-1); else add(8*v-q.r2,1-q.s,c,g,-1);} }
 for(size_t c=0;c<P.size();c++){auto&q=P[c]; if(sing[c][0])add(q.r2,q.s,c,-1,sing[c][0]); if(sing[c][1])add(-q.r2,1-q.s,c,-2,sing[c][1]);}
 p.n=nb; int T=p.val.size(); unordered_map<int,VI> by; for(int x=0;x<T;x++)by[p.val[x]*2+p.sd[x]].push_back(x); p.J.resize(T); for(int x=0;x<T;x++)for(int j=0;j<14;j++){auto it=by.find((2*j*j*j-p.val[x])*2+(sided?1-p.sd[x]:0)); if(it!=by.end())for(int y:it->second)if(y!=x&&!(p.cl[x]==p.cl[y]&&p.sbit[x]<0&&p.sbit[y]<0))p.J[x].push_back(y);}
 return p;}
struct Step{int c,mode,g1,g2;}; // mode 0 U,1 C,2 single (g1=-1: +r, -2: -r)
static int dfs(const Prob&p,int tv,int ts,int uv,int us,XR&r,long limit,vector<Step>*out){ // 1 found,0 exhausted,-1 limit
 uint32_t full=(1u<<p.n)-1; unordered_set<uint64_t> seen; long cnt=0; vector<Step> st; function<bool(int,uint32_t)> enter; int T=p.val.size();
 auto after=[&](int z,uint32_t m)->bool{ if(m==full)return p.val[z]==uv&&p.sd[z]==us; if(p.val[z]==uv&&p.sd[z]==us)return false; if(!seen.insert((uint64_t)m<<12|z).second)return false; if(++cnt>limit)return false; auto&J=p.J[z]; int d=J.size(); if(!d)return false; int o=r.r(d); for(int pass=0;pass<2;pass++)for(int q=0;q<d;q++){int y=J[(o+q)%d]; if((p.sbit[y]>=0?0:1)!=pass)continue; if(enter(y,m))return true; if(cnt>limit)return false;} return false;};
 enter=[&](int y,uint32_t m)->bool{ if(p.val[y]==tv&&p.sd[y]==ts&&m)return false; int c=p.cl[y]; if(p.sbit[y]>=0){uint32_t b=1u<<p.sbit[y]; if(m&b)return false; st.push_back({c,2,p.gi[y],0}); if(after(y,m|b))return true; st.pop_back(); return false;} if(m>>c&1)return false; int g=p.gi[y]; auto&P=p.P[c]; for(int q0=0,o=r.r(2);q0<2;q0++){int md=(q0+o)&1; const Rel*R=md?P.C:P.U; if(!R||(md==0&&(m&P.bU)))continue; auto&L=(*R)[g]; int d=L.size(); if(!d)continue; int o2=r.r(d); for(int q=0;q<d;q++){int h=L[(o2+q)%d]; st.push_back({c,md,g,h}); if(after(p.loc[c].at(h),m|(md?P.bC:P.bU)))return true; st.pop_back(); if(cnt>limit)return false;}} return false;};
 for(int x=0;x<T;x++)if(p.val[x]==tv&&p.sd[x]==ts){if(enter(x,0)){if(out)*out=st;return 1;} if(cnt>limit)return -1;} return 0;}
static bool findrow(const Prob&p,int tv,int ts,int uv,int us,XR&r,int eff,vector<Step>*out=nullptr){ for(int z=0;z<eff;z++){int y=dfs(p,tv,ts,uv,us,r,2000<<(z/8),out); if(y==1)return true; if(y==0)return false;} return false;}
