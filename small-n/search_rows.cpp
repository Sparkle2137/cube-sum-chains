// build: g++ -O2 -o search_rows small-n/search_rows.cpp      usage: ./search_rows 2 472
// Exhaustive search: is there a row of 1..n with cube neighbour sums?
// Add vertex 0 joined to every number: a row is a Hamiltonian cycle through 0. Branch on edges; deductions used:
// a vertex with two chosen edges loses the others; a vertex with only two edges left has both chosen;
// an edge that would close a cycle too early is removed.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int n;long nodes;
struct S{vector<vector<int>>a;vector<vector<int>>c;vector<int>e,len;}; // allowed edges, chosen edges, other end of the chosen chain, its size
static bool has(const vector<int>&v,int x){return find(v.begin(),v.end(),x)!=v.end();}
static void del(vector<int>&v,int x){v.erase(find(v.begin(),v.end(),x));}
static bool rem(S&s,int x,int y,vector<int>&q){del(s.a[x],y);del(s.a[y],x);q.push_back(x);q.push_back(y);return s.a[x].size()>=2&&s.a[y].size()>=2;}
static bool take(S&s,int x,int y,vector<int>&q){
  if(has(s.c[x],y))return true; if(s.c[x].size()>=2||s.c[y].size()>=2)return false;
  int ex=s.e[x],ey=s.e[y],L=s.len[ex]+s.len[ey];
  if(ex==y){ if(s.len[x]!=n+1)return false; s.c[x].push_back(y);s.c[y].push_back(x);return true;}
  s.c[x].push_back(y);s.c[y].push_back(x);s.e[ex]=ey;s.e[ey]=ex;s.len[ex]=s.len[ey]=L;
  for(int z:{x,y})if(s.c[z].size()==2){vector<int>t=s.a[z];for(int w:t)if(!has(s.c[z],w))if(!rem(s,z,w,q))return false;}
  if(L<n+1&&has(s.a[ex],ey)&&!has(s.c[ex],ey))if(!rem(s,ex,ey,q))return false;
  q.push_back(ex);q.push_back(ey);return true;}
static bool prop(S&s,vector<int>q){while(!q.empty()){int x=q.back();q.pop_back();if(s.a[x].size()<2)return false;if(s.a[x].size()==2){vector<int>t=s.a[x];for(int y:t)if(!take(s,x,y,q))return false;}}return true;}
static bool go(S s,vector<int>q){nodes++;if(!prop(s,q))return false;
  int b=-1,bd=1e9;for(int x=0;x<=n;x++)if(s.c[x].size()<2){int d=s.a[x].size()*2-s.c[x].size();if(d<bd){bd=d;b=x;}}
  if(b<0)return true;
  vector<int>t=s.a[b];int y=-1;for(int w:t)if(!has(s.c[b],w)){y=w;break;}
  {S u=s;vector<int>r;if(take(u,b,y,r)&&go(u,r))return true;}
  {S u=s;vector<int>r;if(rem(u,b,y,r)&&go(u,r))return true;}
  return false;}
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]);for(n=lo;n<=hi;n++){S s;s.a.assign(n+1,{});s.c=s.a;s.e.resize(n+1);s.len.assign(n+1,1);
  for(int x=0;x<=n;x++)s.e[x]=x; for(int x=1;x<=n;x++){s.a[0].push_back(x);s.a[x].push_back(0);}
  for(int k=1;k<=12;k++)for(int x=1;x<=n;x++){int y=k*k*k-x;if(y>x&&y<=n){s.a[x].push_back(y);s.a[y].push_back(x);}}
  nodes=0;bool dead=false;vector<int>q;for(int x=0;x<=n;x++){if(s.a[x].size()<2)dead=true;q.push_back(x);}
  bool r=!dead&&go(s,q);printf("%d %s %ld\n",n,r?"ROW":"NONE",nodes);fflush(stdout);}}
