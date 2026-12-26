// forward closure: grow a small closed family inside the greatest fixpoint
#include "common.h"
mt19937_64 rng; Fam GF,GFt; // S greatest fixpoint
struct Pr{int T,a,b; bool operator<(const Pr&o)const{return tie(T,a,b)<tie(o.T,o.a,o.b);} };
static bool symT(int T){return T==Z||T==U||T==A||T==H||T==B;}
Pr canon(int T,int a,int b){ if(symT(T)&&a>b) swap(a,b); return {T,a,b}; }
struct Piece{int c,s0,i0,s1,i1;};
struct Chain{int split; vector<Piece> p;};
static void addPair(Fam&W,Pr p){ W.f[p.T][p.a][p.b]=1; if(symT(p.T)) W.f[p.T][p.b][p.a]=1; }
// min cost chain; returns cost or 99
typedef array<BS,2> A2;
int solveMin(Table&tb,const Fam&W,const Fam&Wt,int st,int en,int maxc,Chain*ch){ int K=tb.K,full=(1<<K)-1; auto&P=tb.ports;auto&ks=tb.cs; static thread_local vector<vector<A2>> R; if((int)R.size()<=maxc) R.resize(maxc+1);
  for(int l=0;l<=maxc;l++) R[l].assign((size_t)(1<<K)*K,A2());
  auto put=[&](int l,int m,int c,int slot,const BS&e){ // entries e in slot
    if(e.none())return; int os=oslot(ks[c],slot); BS w,f; for(int i=e._Find_first();i<MX;i=e._Find_next(i)){ if(ks[c].ty==::S){w[0]=1;} else { w|=partners(W,Wt,ks[c],slot,i); if(l<maxc) f|=partners(GF,GFt,ks[c],slot,i);} } R[l][(size_t)m*K+c][os]|=w; if(l<maxc) R[l+1][(size_t)m*K+c][os]|=f; };
  { BS e; e[P[st].idx]=1; put(0,1<<P[st].c,P[st].c,P[st].slot,e); }
  vector<A2> ent(K); for(int l=0;l<=maxc;l++){ for(int m=1;m<full;m++){ for(auto&e:ent){e[0].reset();e[1].reset();} bool any=false; for(int c=0;c<K;c++) if(m>>c&1) for(int s=0;s<2;s++){ auto&b=R[l][(size_t)m*K+c][s]; for(int i=b._Find_first();i<MX;i=b._Find_next(i)){ for(int q:tb.adj[tb.pid[c][s][i]]) if(!(m>>P[q].c&1)){ent[P[q].c][P[q].slot][P[q].idx]=1;any=true;} } } if(!any)continue; for(int c=0;c<K;c++) if(!(m>>c&1)) for(int s=0;s<2;s++) put(l,m|1<<c,c,s,ent[c][s]); }
    if(R[l][(size_t)full*K+P[en].c][P[en].slot][P[en].idx]){ if(ch){ // traceback
        ch->p.clear(); int m=full,c=P[en].c,s=P[en].slot,i=P[en].idx,L=l; while(1){ // piece c exits at (s,i) with level L: find entry
            int es=oslot(ks[c],s); vector<array<int,5>> cand; // entry idx, level, prev c,s,i
            for(int pass=0;pass<2;pass++){ int le=L-pass; if(le<0) continue; if(ks[c].ty==::S&&pass) continue; BS en2; if(ks[c].ty==::S) en2[0]=1; else en2=pass==0?partners(W,Wt,ks[c],s,i):partners(GF,GFt,ks[c],s,i);
              for(int j=en2._Find_first();j<MX;j=en2._Find_next(j)){ int pj=tb.pid[c][es][j]; if(pj<0)continue; if(m==(1<<c)){ if(pj==st&&le==0) cand.push_back({j,le,-1,0,0}); continue; } for(int q:tb.adj[pj]) if((m>>P[q].c&1)&&P[q].c!=c&&R[le][(size_t)(m^(1<<c))*K+P[q].c][P[q].slot][P[q].idx]) cand.push_back({j,le,P[q].c,P[q].slot,P[q].idx}); } if(!cand.empty()) break; }
            if(cand.empty()){fprintf(stderr,"tb fail\n");exit(1);} auto x=cand[rng()%cand.size()]; ch->p.push_back({c,es,x[0],s,i}); if(x[2]<0) break; m^=1<<c; L=x[1]; c=x[2];s=x[3];i=x[4]; }
        reverse(ch->p.begin(),ch->p.end()); }
      return l; } }
  return 99; }
int portst(Table&X,Pr p,int which){ bool h=halfT(p.T); int v=which?p.b:p.a; int side=p.T>=A?2:(which&&two(p.T)?1:0); return X.portOf(h?2*v+1:2*v,side); }

struct Sol{ set<Pr> have; map<pair<Pr,int>,pair<int,Chain>> ch; };
vector<Pr> usedBy(Table&X,const Chain&c){ vector<Pr> r; for(auto&pc:c.p){ int ty=X.cs[pc.c].ty; if(ty==::S)continue; int a=pc.i0,b=pc.i1; if(two(ty)&&pc.s0==1)swap(a,b); r.push_back(canon(ty,a,b)); } return r; }
bool findCh(Pr p,int t,const Fam&W,const Fam&Wt,int maxc,int&bs,Chain&bch,int&bc){ bc=99; auto&L=TB[p.T][t]; vector<int> o(L.size()); iota(o.begin(),o.end(),0); shuffle(o.begin(),o.end(),rng); stable_sort(o.begin(),o.end(),[&](int a,int b){return L[a].K<L[b].K;}); for(int i:o){ if(bc==0)break; Table&X=L[i]; int s=portst(X,p,0),e=portst(X,p,1); if(s<0||e<0)continue; Chain ch; int co=solveMin(X,W,Wt,s,e,min(bc-1,maxc),&ch); if(co<bc){bc=co;bch=ch;bs=i;} } return bc<99; }
Fam famOf(const set<Pr>&h){Fam W; for(auto&p:h)addPair(W,p); return W;}
double wt(const set<Pr>&h){ return h.size(); }
bool close(Sol&s,int cap){ Fam W=famOf(s.have); while(1){ vector<pair<Pr,int>> need; for(auto&p:s.have) for(int t:{4,3,5,2,6,1,7,0}) if(!s.ch.count({p,t})) need.push_back({p,t}); if(need.empty()) return true; if((int)s.have.size()>cap) return false; auto [p,t]=need[rng()%need.size()]; Fam Wt=transp(W); int bs,bc;Chain c; if(!findCh(p,t,W,Wt,8,bs,c,bc)) return false; for(auto&q:usedBy(TB[p.T][t][bs],c)) if(s.have.insert(q).second) addPair(W,q); s.ch[{p,t}]={bs,c}; } }
void prune(Sol&s){ // keep reachable from one A pair (try each, best)
  set<Pr> best=s.have; for(auto&r:s.have) if(r.T==A){ set<Pr> v; vector<Pr> st{r}; v.insert(r); while(!st.empty()){ Pr p=st.back();st.pop_back(); for(int t=0;t<8;t++){ auto&x=s.ch[{p,t}]; for(auto&q:usedBy(TB[p.T][t][x.first],x.second)) if(v.insert(q).second) st.push_back(q); } } if(v.size()<best.size()) best=v; } s.have=best; for(auto it=s.ch.begin();it!=s.ch.end();) if(!best.count(it->first.first)) it=s.ch.erase(it); else ++it; }
bool tryRemove(Sol&s,Pr p){ set<Pr> h=s.have; h.erase(p); Fam W=famOf(h),Wt=transp(W); vector<pair<pair<Pr,int>,pair<int,Chain>>> nw; for(auto&x:s.ch){ if(!(x.first.first<p)&&!(p<x.first.first)) continue; bool u=false; for(auto&q:usedBy(TB[x.first.first.T][x.first.second][x.second.first],x.second.second)) if(!(q<p)&&!(p<q)) u=true; if(!u)continue; int bs,bc;Chain c; if(!findCh(x.first.first,x.first.second,W,Wt,0,bs,c,bc)) return false; nw.push_back({x.first,{bs,c}}); } for(auto&x:nw)s.ch[x.first]=x.second; for(int t=0;t<8;t++)s.ch.erase({p,t}); s.have=h; return true; }
void shrink(Sol&s,time_t end){ bool ch=true; while(ch&&time(0)<end){ ch=false; vector<Pr> o(s.have.begin(),s.have.end()); shuffle(o.begin(),o.end(),rng); for(auto&p:o){ if(time(0)>=end)break; if(!s.have.count(p))continue; int na=0; for(auto&q:s.have)na+=q.T==A; if(p.T==A&&na==1)continue; if(tryRemove(s,p)){ch=true;} } prune(s);} }

int main(int c,char**v){ // dump M family out
  M=atoi(v[1]); rng.seed(7); mkTB(2); Sol cur; { ifstream f(v[2]); char T;int a,b; while(f>>T>>a>>b){ Pr p{(int)string(TN).find(T),a,b}; cur.have.insert(p);} } GF=famOf(cur.have); GFt=transp(GF);
  size_t n0=cur.have.size(); if(!close(cur,1000)||cur.have.size()!=n0){puts("not closed");return 1;} map<Pr,int> id; FILE*o=fopen((string(v[3])+"/family.txt").c_str(),"w"); fprintf(o,"# id type a b   (ends; for half-integer types B,U,H the end is a+1/2, b+1/2). C,D,B: a on side L, b on side R. Z,U: both ends on side L. A,H: no sides.\n"); int k=0; for(auto&p:cur.have){id[p]=k; fprintf(o,"%d %c %d %d\n",k,TN[p.T],p.a,p.b); k++;} fclose(o);
  o=fopen((string(v[3])+"/tables.txt").c_str(),"w"); fprintf(o,"# id t K  then K pieces. piece = fid delta q side dir : object fid of size m+delta, first side x->8x+q placed on side, second side y->8y-q on the other side, dir + means a..b, - means b..a.\n# single element: s value side. ALL q and values are DOUBLED (q=1 means 1/2). side P = no sides. Output size n'=8m+t.\n");
  for(auto&p:cur.have)for(int t=0;t<8;t++){ auto&x=cur.ch[{p,t}]; Table&X=TB[p.T][t][x.first]; int n=3200+t; ll hL,hR; bool h=halfT(p.T); if(p.T==U){hL=2*n+1;hR=2*n-1;}else if(h)hL=hR=2*n-1;else{hL=2*n;hR=2*(n+(p.T==C));}
    fprintf(o,"%d %d %zu",id[p],t,x.second.p.size()); for(auto&pc:x.second.p){ auto&k=X.cs[pc.c]; const char*sd=p.T>=A?"P":(k.mir?"R":"L"); if(k.ty==::S){ fprintf(o," | s %d %s",abs(k.q),sd); if(k.q<0)abort(); continue;} ll hi=k.mir?hR:hL; ll Xm=(hi-k.q)>=0?(hi-k.q)/8:0; if((Xm&1)!=k.half)Xm--; ll sz=k.half?(Xm+1)/2:Xm/2; if(k.ty==U)sz--; int a=pc.i0,b=pc.i1; bool rev=false; if(two(k.ty)&&pc.s0==1){swap(a,b);rev=true;} Pr q=canon(k.ty,a,b); if(!two(k.ty)&&(q.a!=a||q.b!=b))rev=true; if(k.ty==B&&(q.a!=a||q.b!=b)){ /* symmetric swap of sides */ fprintf(o," | %d %lld %d %s %s",id.at(q),sz-400,-k.q,sd[0]=='L'?"R":sd[0]=='R'?"L":"P",rev?"+":"-"); if(k.q!=0)abort(); continue;} fprintf(o," | %d %lld %d %s %s",id.at(q),sz-400,k.q,sd,rev?"-":"+"); } fprintf(o,"\n"); } fclose(o); puts("ok"); }
