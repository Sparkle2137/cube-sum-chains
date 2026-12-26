#include "fix.cpp"
#include <thread>
#include <atomic>
static Fam fullFam(){ Fam F; for(int T=0;T<NT;T++)for(int a=0;a<=M;a++)for(int b=0;b<=M;b++){ if(T==C&&b>=1)F.f[T][a][b]=1; if(T==Z&&a!=b)F.f[T][a][b]=1; if(T==B)F.f[T][a][b]=1; if((T==U||T==H)&&a!=b)F.f[T][a][b]=1; if(T==A&&a!=b&&a&&b)F.f[T][a][b]=1; if(T==D&&a&&b)F.f[T][a][b]=1;} return F; }
static vector<vector<vector<Table>>> TB; // [T][t] list of split variants, by increasing split count
static void mkTB(int maxs,int n0=3200){ TB.assign(NT,vector<vector<Table>>(8)); for(int T=0;T<NT;T++)for(int t=0;t<8;t++){ auto cs=build(T,n0+t); int zm=0; for(size_t i=0;i<cs.size();i++) if(cs[i].ty==Z) zm|=1<<i; for(int k=0;k<=maxs;k++) for(int s=0;s<(1<<cs.size());s++) if((s&~zm)==0&&__builtin_popcount(s)==k){ Table X; X.mk(T,n0+t,s); TB[T][t].push_back(X);} } }
// set of b reachable for output (T,a) at residue t; stops early if covers want
static BS outs(int T,int t,int a,const Fam&F,const Fam&G,const BS&want){ bool h=halfT(T); BS ok; vector<char> out; for(auto&X:TB[T][t]){ int st=X.portOf(h?2*a+1:2*a,T>=A?2:0); if(st<0) continue; reachAll(X,F,G,st,out); int sd=two(T)?1:(T>=A?2:0); for(size_t p=0;p<X.ports.size();p++) if(out[p]){ auto&q=X.ports[p]; if(q.side==sd&&(q.v&1)==h&&(q.v/2)<MX) ok[q.v/2]=1; } if((want&~ok).none()) break; } return ok&want; }
