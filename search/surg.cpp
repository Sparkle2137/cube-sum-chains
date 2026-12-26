// surgery table search. doubled units: value2 = 2*value; edge iff sum = 2 j^3
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef pair<int,int> pii;
mt19937_64 rng;
static bool isc2(ll s){ if(s&1||s<=0) return false; s/=2; ll r=llround(cbrt((double)s)); return r*r*r==s; }
struct Node{int v; int s;}; // s: 0=L,1=R, 2=plain
struct Opt{int v0,s0,v1,s1; int x,y; /*base edge X,Y */ bool sw;};
struct Item{ vector<Opt> o; string name; };
enum {A=0,H=1,D=2,DH=3,DU=4,DHU=5};
const char*TN[]={"A","H","D","DH","D+","DH+"};
struct Par{ vector<pii> P[4]; pii E[2]; }; // P[A],P[H] unordered; P[D],P[DH] (L,R) ; E[0]=ends of D+ (doubled), E[1]=ends of DH+
int cntX(int par,int P,ll M){ // number of X>=1 parity par with 8X+P<=M
  ll q=(M-P)>=0?(M-P)/8:-1; if(q<1) return 0; if(par==0) return q/2; return (q+1)/2; }
// build items for output type T, size n (L size n+1 if unbalanced, R size n)
bool halfT(int T){return T==H||T==DH||T==DHU;}
vector<Item> items(int T,int n,const Par&p){
  vector<Item> r; bool h=halfT(T), plain=(T==A||T==H); int nl=n+((T==DU||T==DHU)?1:0), nr=n;
  ll ML=h?2*nl-1:2*nl, MR=h?2*nr-1:2*nr;
  auto comp=[&](int par,int P){ // L: 8X+P , R: 8Y-P
    int cl=cntX(par,P,ML), cr=cntX(par,-P,MR); Item it; it.name=string(par?"h":"i")+to_string(P);
    int sl=plain?2:0, sr=plain?2:1;
    if(cl==cr){ for(auto e:p.P[par?DH:D]){ it.o.push_back({8*e.first+P,sl,8*e.second-P,sr,e.first,e.second,false}); it.o.push_back({8*e.second+P,sl,8*e.first-P,sr,e.first,e.second,true}); } }
    else if(cl==cr+1){ auto e=p.E[par]; it.o.push_back({8*e.first+P,sl,8*e.second+P,sl,-1,0,false}); }
    else if(cr==cl+1){ auto e=p.E[par]; it.o.push_back({8*e.first-P,sr,8*e.second-P,sr,-1,0,true}); }
    else {fprintf(stderr,"bad count\n");exit(1);}
    r.push_back(it); };
  auto compSelf=[&](int par){ Item it; it.name=par?"H":"A"; for(auto e:p.P[par?H:A]) it.o.push_back({8*e.first,2,8*e.second,2,e.first,e.second,false}); r.push_back(it);};
  if(plain){ if(!h){compSelf(0);compSelf(1);for(int P:{2,4,6})comp(0,P);} else for(int P:{1,3,5,7})comp(0,P); }
  else { if(!h){ for(int P:{0,2,-2,4,-4,6,-6})comp(0,P); comp(1,0);} else for(int P:{1,-1,3,-3,5,-5,7,-7})comp(0,P); }
  for(int v=(h?1:2); v<=(h?7:6); v+=2){ if(plain) {Item it; it.name="s"+to_string(v); it.o.push_back({v,2,v,2,-2,0,false}); r.push_back(it);} else for(int s=0;s<2;s++){Item it; it.name="s"+to_string(v)+"LR"[s]; it.o.push_back({v,s,v,s,-2,0,false}); r.push_back(it);} }
  return r;
}
struct Solver{
  vector<Item> it; vector<array<int,4>> req; // required links (v,s,v,s)
  bool virt; int e1,e2; int N; vector<int> used; vector<array<int,3>> path; ll nodes,lim; bool minimal; 
  map<pair<int,int>,vector<array<int,2>>> req1; // vertex -> required partners
  bool link(int a,int sa,int b,int sb){ if(virt&&sa==0&&sb==0&&((a==e1&&b==e2)||(a==e2&&b==e1))) return true; if(sa!=2&&sa==sb) return false; if(a==b&&sa==sb) return false; return isc2((ll)a+b);}
  // each item traversed: (item,opt,dir): enters at end dir, leaves at other
  // check requirement: for singles, vertex with required partners must have them
  bool okreq(int a,int sa,int b,int sb, int&got){ return true; }
  int cntreq(){ int L=path.size(); int c=0; for(auto&q:req){ bool f=false; for(int i=0;i<L&&!f;i++){ int j=(i+1)%L; auto E=ends(path[i]); auto F=ends(path[j]); int a=E[2],sa=E[3],b=F[0],sb=F[1]; if((a==q[0]&&sa==q[1]&&b==q[2]&&sb==q[3])||(a==q[2]&&sa==q[3]&&b==q[0]&&sb==q[1])) f=true;} c+=f;} return c;}
  array<int,4> ends(const array<int,3>&t){ auto&o=it[t[0]].o[t[1]]; if(t[2]==0) return {o.v0,o.s0,o.v1,o.s1}; return {o.v1,o.s1,o.v0,o.s0}; }
  bool dfs(){ if(++nodes>lim) return false; auto E=ends(path.back()); int a=E[2],sa=E[3];
    if((int)path.size()==N){ auto F=ends(path[0]); if(!link(a,sa,F[0],F[1])) return false; return cntreq()==(int)req.size(); }
    // required partners of leaving vertex: prev partner known
    auto rq=req1.find({a,sa}); vector<array<int,2>> need; 
    if(rq!=req1.end()){ need=rq->second; if(path.size()>1){ auto Q=ends(path[path.size()-2]); auto M=ends(path.back()); if(M[0]==a&&M[1]==sa) for(size_t i=0;i<need.size();i++) if(need[i][0]==Q[2]&&need[i][1]==Q[3]){need.erase(need.begin()+i);break;} } if(need.size()>1&&path.size()>1) return false; }
    for(int i=0;i<N;i++) if(!used[i]) for(int k=0;k<(int)it[i].o.size();k++) for(int d=0;d<2;d++){ if(d&&it[i].o[k].x==-2) continue; array<int,3> t{i,k,d}; auto F=ends(t); if(!link(a,sa,F[0],F[1])) continue; if(need.size()==1&&path.size()>1&&!(need[0][0]==F[0]&&need[0][1]==F[1])) continue;
      used[i]=1; path.push_back(t); if(dfs()) return true; path.pop_back(); used[i]=0; if(nodes>lim) return false; }
    return false; }
  bool solve(ll L){ N=it.size(); lim=L; nodes=0; used.assign(N,0); path.clear(); for(auto&q:req){ req1[{q[0],q[1]}].push_back({q[2],q[3]}); req1[{q[2],q[3]}].push_back({q[0],q[1]}); }
    int st=N-1; used[st]=1; path.push_back({st,0,0}); return dfs(); }
};
Solver mk(int T,int n,const Par&p){ Solver s; s.it=items(T,n,p); bool plain=(T==A||T==H); s.virt=false; if(T==DU||T==DHU){ s.virt=true; s.e1=p.E[halfT(T)].first; s.e2=p.E[halfT(T)].second; s.req.push_back({s.e1,0,s.e2,0}); }
  else for(auto e:p.P[T]) s.req.push_back({e.first,plain?2:0,e.second,plain?2:1}); return s; }
string show(Solver&s){ string r; for(auto&t:s.path){ auto E=s.ends(t); auto f=[&](int v,int sd){ return (v%2?to_string(v)+"/2":to_string(v/2))+(sd==2?"":sd?"R":"L");}; if(s.it[t[0]].o[t[1]].x==-2) r+=f(E[0],E[1])+" - "; else r+="["+f(E[0],E[1])+" ~"+s.it[t[0]].name+"~ "+f(E[2],E[3])+"] - "; } return r;}
int main(int c,char**v){
  rng.seed(c>1?atoi(v[1]):1); int J=c>2?atoi(v[2]):5; int pd=c>3?atoi(v[3]):4, pdh=c>4?atoi(v[4]):2; ll LIM=c>5?atoll(v[5]):20000;
  vector<pii> cD,cDH; for(int j=2;j<=J;j++) for(int a=2;a<=6;a+=2){int b=2*j*j*j-a; if(b>a){cD.push_back({a,b});cD.push_back({b,a});}}
  for(int j=1;j<=J;j++) for(int a=1;a<=7;a+=2){int b=2*j*j*j-a; if(b==a)cDH.push_back({a,a}); else if(b>a){cDH.push_back({a,b});cDH.push_back({b,a});}}
  auto rnd=[&](int n){return (int)(rng()%n);};
  auto rndP=[&](vector<pii>&C,int k){ vector<pii> r; map<pii,int> deg; int tr=0; while((int)r.size()<k&&tr++<1000){ auto e=C[rnd(C.size())]; if(find(r.begin(),r.end(),e)!=r.end()) continue; pii l{e.first,0},q{e.second,1}; if(deg[l]>=2||deg[q]>=2) continue; deg[l]++;deg[q]++; r.push_back(e);} return r;};
  auto rndE=[&](int par){ int M=par?39:40; pii e; do{ e.first=par?2*rnd(M/2)+1:2*(rnd(M/2)+1); e.second=par?2*rnd(M/2)+1:2*(rnd(M/2)+1);}while(e.first>=e.second); return e;};
  const int n0=8*300; // representative sizes with each residue
  auto score=[&](const Par&p,bool pr){ int sc=0; for(int T:{D,DU,DH,DHU}) for(int t=0;t<8;t++){ auto s=mk(T,n0+t,p); bool ok=s.solve(LIM); sc+=ok; if(pr) printf("%s t=%d %s nodes=%lld %s\n",TN[T],t,ok?"OK":"--",s.nodes,ok?show(s).c_str():""); } return sc; };
  int best=-1; time_t T0=time(0); int TL=c>6?atoi(v[6]):60;
  while(time(0)-T0<TL){ Par p; p.P[D]=rndP(cD,pd); p.P[DH]=rndP(cDH,pdh); p.E[0]=rndE(0); p.E[1]=rndE(1); int cur=score(p,false); int stale=0;
    while(stale<150&&time(0)-T0<TL){ Par q=p; int w=rnd(6); if(w<2){ q.P[D][rnd(pd)]=cD[rnd(cD.size())]; set<pii> S(q.P[D].begin(),q.P[D].end()); if((int)S.size()<pd) continue; } else if(w==2){ q.P[DH][rnd(pdh)]=cDH[rnd(cDH.size())]; set<pii> S(q.P[DH].begin(),q.P[DH].end()); if((int)S.size()<pdh) continue;} else if(w==5) q.E[1]=rndE(1); else q.E[0]=rndE(0);
      int sc=score(q,false); if(sc>=cur){ if(sc>cur) stale=0; else stale++; cur=sc;p=q; } else stale++;
      if(cur>best){best=cur; printf("best %d/32 PD:",best); for(auto e:p.P[D]) printf("(%d,%d)",e.first,e.second); printf(" PDH:"); for(auto e:p.P[DH]) printf("(%d,%d)",e.first,e.second); printf(" E (%d,%d) (%d,%d)\n",p.E[0].first,p.E[0].second,p.E[1].first,p.E[1].second); if(best>0&&(best==32)) score(p,true); fflush(stdout); if(best==32) return 0; } } }
}
