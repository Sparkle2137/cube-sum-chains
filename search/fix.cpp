// greatest fixpoint of end-pair families. All objects are Hamiltonian paths with prescribed ends.
// types: C: L{0..n},R{1..n+1}, ends (L,R); Z: L{0..n},R{1..n}, ends (L,L); B: L,R halves {1/2..n-1/2}, ends (L,R); U: L halves n+1,R halves n, ends(L,L); A plain ints 1..n; H plain halves
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
enum {C=0,Z=1,B=2,U=3,D=4,A=5,H=6,S=7}; static const char*TN="CZBUDAHS"; const int NT=7; static bool halfT(int T){return T==H||T==B||T==U;} static bool two(int T){return T==C||T==B||T==D;}
static bool isc2(ll s){ if(s&1||s<=0) return false; s/=2; ll r=llround(cbrt((double)s)); return r*r*r==s; }
const int MX=256; typedef bitset<MX> BS; int M; // ends index: ints value i (0..M), halves value i+1/2 -> doubled 2i+1
struct Fam{ BS f[7][MX]; /* f[T][a] = set of partners b. C,B: a in L,b in R. Z,U,A,H symmetric */ };
struct Comp{int ty; int q; bool mir; bool half;};// ty type; first side ("L" of type) values 8X+q located on side mir?R:L ; second side values 8Y-q
static ll fl(ll a,ll b){return a>=0?a/b:-((-a+b-1)/b);}
vector<Comp> build(int T,int n){ vector<Comp> r; bool plain=T>=A; ll loL,hiL,loR,hiR; bool h=(T==H||T==B||T==U);
  if(T==A||T==D){loL=loR=2;hiL=hiR=2*n;} else if(T==H||T==B){loL=loR=1;hiL=hiR=2*n-1;} else if(T==U){loL=loR=1;hiL=2*n+1;hiR=2*n-1;} else {loL=0;loR=2;hiL=2*n;hiR=2*(n+(T==C));}
  auto comp=[&](int par,int P){ auto rg=[&](ll lo,ll hi,int P,ll&a,ll&b){ a=-fl(-(lo-P),8); b=fl(hi-P,8); if(((a%2)+2)%2!=par) a++; if(((b%2)+2)%2!=par) b--; }; ll a,b,c,d; rg(loL,hiL,P,a,b); rg(loR,hiR,-P,c,d); int ty; bool mir=false;
    if(par){ if(a!=1||c!=1) abort(); if(b==d)ty=B; else if(b==d+2)ty=U; else if(d==b+2){ty=U;mir=true;} else abort(); }
    else { if(a==2&&c==2){ if(b!=d) abort(); ty=D; r.push_back({D,P,false,false}); return; } if(a==0&&c==2){} else if(a==2&&c==0){mir=true;swap(a,c);swap(b,d);} else abort(); if(d==b+2)ty=C; else if(d==b)ty=Z; else abort(); }
    r.push_back({ty,mir?-P:P,mir,(bool)par}); };
  if(plain){ if(!h){ r.push_back({A,0,false,false}); r.push_back({H,0,false,true}); for(int P:{2,4,6})comp(0,P);} else for(int P:{1,3,5,7})comp(0,P);} 
  else { if(!h){for(int P:{0,2,-2,4,-4,6,-6})comp(0,P);comp(1,0);} else for(int P:{1,-1,3,-3,5,-5,7,-7})comp(0,P);} return r; }
// port = (comp, end slot side s∈{0,1}, idx). For types with ends (L,R): slot0=a side,slot1=b side. For symmetric types: slot0 only
struct Port{int c,slot,idx;int v,side;};
struct Table{ int T,t; vector<Comp> cs; int K; vector<Port> ports; vector<vector<vector<int>>> pid; vector<vector<int>> adj; 
  void mk(int T_,int n,int split){ T=T_;cs=build(T,n);K=cs.size(); for(int i=0;i<K;i++) if(split>>i&1){ cs[i].ty=D; Comp q=cs[i]; q.ty=S; cs.push_back(q);} K=cs.size(); bool plain=T>=A; pid.assign(K,vector<vector<int>>(2,vector<int>(MX,-1))); for(int c=0;c<K;c++){ auto&k=cs[c]; bool tw=two(k.ty); for(int s=0;s<(tw?2:1);s++) for(int i=0;i<=M;i++){ if(!k.half&&i==0&&(s==1||k.ty==A||k.ty==D)) continue; if(k.ty==S&&i>0) continue; int X=k.half?2*i+1:2*i; int v=s==0?8*X+k.q:8*X-k.q; int side=plain?2:((s==0)!=k.mir?0:1); pid[c][s][i]=ports.size(); ports.push_back({c,s,i,v,side}); } }
    unordered_map<int,vector<int>> by; for(size_t p=0;p<ports.size();p++) by[ports[p].v].push_back(p); adj.assign(ports.size(),{}); for(size_t p=0;p<ports.size();p++) for(int j=1;;j++){ int w=2*j*j*j-ports[p].v; if(w<0) continue; if(w>16*(M+2)) break; auto it=by.find(w); if(it==by.end()) continue; for(int q:it->second) if(ports[q].c!=ports[p].c&&(plain||ports[q].side!=ports[p].side)) adj[p].push_back(q); } }
  int portOf(int v,int side){ for(size_t p=0;p<ports.size();p++) if(ports[p].v==v&&ports[p].side==side) return p; return -1; }
};
// partners of port p within its comp given family
static inline BS partners(const Fam&F,const Fam&G,const Comp&k,int slot,int idx){ if(k.ty==S){BS b;b[0]=1;return b;} return slot==0?F.f[k.ty][idx]:G.f[k.ty][idx]; } // G = transpose
static int oslot(const Comp&k,int slot){ return two(k.ty)?1-slot:0; }
Fam transp(const Fam&F){ Fam G=F; for(int T:{C,B,D}){ for(int i=0;i<MX;i++)G.f[T][i].reset(); for(int i=0;i<MX;i++)for(int j=F.f[T][i]._Find_first();j<MX;j=F.f[T][i]._Find_next(j)) G.f[T][j][i]=1; } return G; }
// from start port p: set of all full-coverage end ports. returns vector<char>
void reachAll(Table&tb,const Fam&F,const Fam&G,int st,vector<char>&out){ int K=tb.K,full=(1<<K)-1; static thread_local vector<array<BS,2>> R; R.assign((size_t)(1<<K)*K,array<BS,2>()); 
  auto&P=tb.ports; auto&ks=tb.cs; { auto&p=P[st]; R[(size_t)(1<<p.c)*K+p.c][oslot(ks[p.c],p.slot)]=partners(F,G,ks[p.c],p.slot,p.idx); }
  vector<array<BS,2>> ent(K); for(int m=1;m<full;m++){ for(auto&e:ent){e[0].reset();e[1].reset();} bool any=false; for(int c=0;c<K;c++) if(m>>c&1) for(int s=0;s<2;s++){ auto&b=R[(size_t)m*K+c][s]; for(int i=b._Find_first();i<MX;i=b._Find_next(i)){ int pp=tb.pid[c][s][i]; for(int q:tb.adj[pp]) if(!(m>>P[q].c&1)){ ent[P[q].c][P[q].slot][P[q].idx]=1; any=true;} } } if(!any) continue;
    for(int c=0;c<K;c++) if(!(m>>c&1)) for(int s=0;s<2;s++){ auto&b=ent[c][s]; if(b.none()) continue; BS o; for(int i=b._Find_first();i<MX;i=b._Find_next(i)) o|=partners(F,G,ks[c],s,i); R[(size_t)(m|1<<c)*K+c][oslot(ks[c],s)]|=o; } }
  out.assign(P.size(),0); for(int c=0;c<K;c++)for(int s=0;s<2;s++){ auto&b=R[(size_t)full*K+c][s]; for(int i=b._Find_first();i<MX;i=b._Find_next(i)) out[tb.pid[c][s][i]]=1; } }
