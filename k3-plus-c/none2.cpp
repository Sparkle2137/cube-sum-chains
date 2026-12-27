// Second exhaustive search, written separately from small.cpp.  usage: none2 none.txt part parts node_limit [v [rule]]
// For each pair (c, n) of the list: is there a row of 1..n with neighbour sums k^3 + c?  Prints ROW (a contradiction to the list), NONE or OPEN.
// Vertex 0 is a dummy joined to all numbers; a row is a Hamiltonian cycle.  State: bit matrix of possible edges, bit matrix of fixed edges.
#include <bits/stdc++.h>
using namespace std; typedef bitset<400> B;
static int n; static long nodes, LIM; static int MODE=3;
struct St { vector<B> may, fix; vector<short> deg, fd, other, size; };   // other/size: for ends of fixed chains
struct Work { St s; vector<short> todo; };
static bool ban(St&s, int x, int y, vector<short>&todo){ if(!s.may[x][y])return true; if(s.fix[x][y])return false; s.may[x][y]=0;s.may[y][x]=0; if(--s.deg[x]<2||--s.deg[y]<2)return false; if(s.deg[x]==2)todo.push_back(x); if(s.deg[y]==2)todo.push_back(y); return true; }
static bool fixe(St&s, int x, int y, vector<short>&todo){ if(s.fix[x][y])return true; if(!s.may[x][y]||s.fd[x]==2||s.fd[y]==2)return false;
  int p=s.other[x],q=s.other[y]; bool closing=(p==y); if(closing&&s.size[x]!=n+1)return false;
  s.fix[x][y]=1;s.fix[y][x]=1;s.fd[x]++;s.fd[y]++; if(closing)return true;
  int z=s.size[p]+s.size[q]; s.other[p]=q;s.other[q]=p;s.size[p]=s.size[q]=z;
  if(z<=n&&s.may[p][q]&&!s.fix[p][q]&&!ban(s,p,q,todo))return false;
  for(int v:{x,y})if(s.fd[v]==2){ B r=s.may[v]&~s.fix[v]; for(int w=r._Find_first();w<400;w=r._Find_next(w))if(!ban(s,v,w,todo))return false; }
  return true; }
static bool settle(St&s, vector<short>&todo){ while(!todo.empty()){ int v=todo.back();todo.pop_back(); if(s.deg[v]<2)return false; if(s.deg[v]==2){ B r=s.may[v]&~s.fix[v]; for(int w=r._Find_first();w<400;w=r._Find_next(w))if(s.may[v][w]&&!fixe(s,v,w,todo))return false; } } return true; }
static int tin[400],low_[400],clk; static bool cutfound;
static void walk(const St&s,int v,int par){ tin[v]=low_[v]=++clk; int kids=0; const B&r=s.may[v]; for(int w=r._Find_first();w<400;w=r._Find_next(w)){ if(w==par)continue; if(tin[w]){low_[v]=min(low_[v],tin[w]);continue;} walk(s,w,v); kids++; low_[v]=min(low_[v],low_[w]); if(par>=0&&low_[w]>=tin[v])cutfound=true; if(cutfound)return; } if(par<0&&kids>1)cutfound=true; }
static bool search(const St&s){ // true: a cycle exists
  if(++nodes>LIM)return false; memset(tin,0,sizeof tin);clk=0;cutfound=false;walk(s,n,-1); if(cutfound||clk!=n+1)return false;
  int best=-1,bv=1<<30; for(int v=0;v<=n;v++)if(s.fd[v]<2){ int k; if(v==0)k=1000000; else if(MODE==3)k=s.deg[v]*2-s.fd[v]; else if(MODE==0)k=(s.deg[v]-s.fd[v])*4-(s.fd[v]==1?3:0); else { int c3=0; B r=s.may[v]&~s.fix[v]; for(int w=r._Find_first();w<400;w=r._Find_next(w))if(w&&s.deg[w]==3)c3++; int o=s.deg[v]-s.fd[v]; k=(MODE==1? (s.fd[v]==1?o:o*(o-1)/2):o)*100-10*c3; } if(k<bv){bv=k;best=v;} } if(best<0)return true;
  // branch: the edges at best, one after another; an edge that was tried is forbidden afterwards
  St t=s; B r=s.may[best]&~s.fix[best]; for(int w=r._Find_first();w<400;w=r._Find_next(w)){ if(!t.may[best][w])continue; if(t.fix[best][w])return search(t); { St u=t; vector<short> td; if(fixe(u,best,w,td)&&settle(u,td)&&search(u))return true; if(nodes>LIM)return false; } vector<short> td; if(!ban(t,best,w,td)||!settle(t,td))return false; if(t.fd[best]==2||MODE==3)return search(t); }
  return false; }
int main(int argc,char**a){ setvbuf(stdout,0,_IOLBF,0); ifstream f(a[1]);int part=atoi(a[2]),parts=atoi(a[3]);LIM=atol(a[4]); if(argc>6)MODE=atoi(a[6]);int c,m,i=0;long none=0,row=0,open=0,mx=0; while(f>>c>>m){ if(i++%parts!=part)continue; n=m; St s; s.may.assign(n+1,B());s.fix=s.may;s.deg.assign(n+1,0);s.fd=s.deg;s.size.assign(n+1,1);s.other.resize(n+1);iota(s.other.begin(),s.other.end(),0);
   set<int> sums; for(int k=0;k*k*k+c<=2*n;k++)sums.insert(k*k*k+c); for(int x=1;x<=n;x++){s.may[0][x]=s.may[x][0]=1; for(int t:sums){int y=t-x;if(y>=1&&y<=n&&y!=x)s.may[x][y]=1;}} vector<short> td; bool ok=true; for(int x=0;x<=n;x++){s.deg[x]=s.may[x].count(); if(s.deg[x]<2)ok=false; td.push_back(x);} nodes=0; bool r=ok&&settle(s,td)&&search(s); mx=max(mx,nodes); if(r){row++;printf("ROW %d %d\n",c,m);} else if(nodes>LIM){open++;printf("OPEN %d %d\n",c,m);} else {none++; if(argc>5)printf("NONE %d %d %ld\n",c,m,nodes);} } printf("none %ld row %ld open %ld max nodes %ld\n",none,row,open,mx); }
