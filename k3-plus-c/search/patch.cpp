// build: g++ -O2 -o search_rows small-n/search_rows.cpp      usage: ./search_rows 2 472
// Exhaustive search: is there a row of 1..n with cube neighbour sums?
// Add vertex 0 joined to every number: a row is a Hamiltonian cycle through 0. Branch on edges; deductions used:
// a vertex with two chosen edges loses the others; a vertex with only two edges left has both chosen;
// an edge that would close a cycle too early is removed.
// Exact search for single base paths that the fast generator misses (not trusted; check_base checks the output).
// usage: patch list.txt node_limit > stream ; list lines: half sided al be cored a b v s v2 s2
#include <cstdio>
#include <cstdint>
#include <map>
#include <fstream>
#include <random>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int n;long nodes;
struct V{uint16_t k=0,d[26]; size_t size()const{return k;} int operator[](int i)const{return d[i];} uint16_t*begin(){return d;} uint16_t*end(){return d+k;} const uint16_t*begin()const{return d;} const uint16_t*end()const{return d+k;} void push_back(int x){if(k==26)abort();d[k++]=x;} void erase(uint16_t*p){for(;p+1<end();p++)*p=p[1];k--;}};
struct S{vector<V>a;vector<V>c;vector<int>e,len;}; // allowed edges, chosen edges, other end of the chosen chain, its size
static bool has(const V&v,int x){return find(v.begin(),v.end(),x)!=v.end();}
static void del(V&v,int x){v.erase(find(v.begin(),v.end(),x));}
static bool rem(S&s,int x,int y,vector<int>&q){del(s.a[x],y);del(s.a[y],x);q.push_back(x);q.push_back(y);return s.a[x].size()>=2&&s.a[y].size()>=2;}
static bool take(S&s,int x,int y,vector<int>&q){
  if(has(s.c[x],y))return true; if(s.c[x].size()>=2||s.c[y].size()>=2)return false;
  int ex=s.e[x],ey=s.e[y],L=s.len[ex]+s.len[ey];
  if(ex==y){ if(s.len[x]!=n+1)return false; s.c[x].push_back(y);s.c[y].push_back(x);return true;}
  s.c[x].push_back(y);s.c[y].push_back(x);s.e[ex]=ey;s.e[ey]=ex;s.len[ex]=s.len[ey]=L;
  for(int z:{x,y})if(s.c[z].size()==2){V t=s.a[z];for(int w:t)if(!has(s.c[z],w))if(!rem(s,z,w,q))return false;}
  if(L<n+1&&has(s.a[ex],ey)&&!has(s.c[ex],ey))if(!rem(s,ex,ey,q))return false;
  q.push_back(ex);q.push_back(ey);return true;}
static bool prop(S&s,vector<int>q){while(!q.empty()){int x=q.back();q.pop_back();if(s.a[x].size()<2)return false;if(s.a[x].size()==2){V t=s.a[x];for(int y:t)if(!take(s,x,y,q))return false;}}return true;}
static long LIM;static vector<V> SOL;
static bool comp(S&s){ // the allowed graph must be connected, and no chosen-chain end may be isolated; cheap test
  vector<char>u(n+1,0);vector<int>st{0};u[0]=1;int k=1;while(!st.empty()){int x=st.back();st.pop_back();for(int y:s.a[x])if(!u[y]){u[y]=1;k++;st.push_back(y);}}return k==n+1;}
static bool art(S&s){ // a Hamiltonian cycle needs a 2-connected graph
  vector<int> d(n+1,-1),lo(n+1,0),it(n+1,0),pa(n+1,-1);int t=0;vector<int>st{0};d[0]=lo[0]=t++;int rc=0;while(!st.empty()){int x=st.back();if(it[x]<(int)s.a[x].size()){int y=s.a[x][it[x]++];if(d[y]<0){pa[y]=x;d[y]=lo[y]=t++;st.push_back(y);if(x==0)rc++;}else if(y!=pa[x])lo[x]=min(lo[x],d[y]);}else{st.pop_back();int p=pa[x];if(p>=0){lo[p]=min(lo[p],lo[x]);if(p!=0&&lo[x]>=d[p])return false;}}}return t==n+1&&rc<=1;}
static bool go(S&s,vector<int>q){ while(true){ nodes++; if(nodes>LIM)return false; if(!prop(s,q))return false; if(!art(s))return false;
  int b=-1,bd=1e9;for(int x=0;x<=n;x++)if(s.c[x].size()<2){int d=s.a[x].size()*2-s.c[x].size();if(d<bd){bd=d;b=x;}}
  if(b<0){SOL=s.c;return true;}
  int y=-1;for(int w:s.a[b])if(!has(s.c[b],w)){y=w;break;}
  {S u=s;vector<int>r;if(take(u,b,y,r)&&go(u,r))return true;} if(nodes>LIM)return false;
  vector<int>r;if(!rem(s,b,y,r))return false; q=r; } }

int main(int argc,char**v){ ifstream f(v[1]); long L0=atol(v[2]); int k[5],a,b,e[4]; int part=argc>3?atoi(v[3]):0,np=argc>4?atoi(v[4]):1,ln=0; while(f>>k[0]>>k[1]>>k[2]>>k[3]>>k[4]>>a>>b>>e[0]>>e[1]>>e[2]>>e[3]){ if(ln++%np!=part)continue;
  int A2=2*a+k[0],B2=2*b+k[0]; bool ok=false; for(int tr=0;tr<12&&!ok;tr++){ vector<pair<int,int>> el{{0,-1}}; for(int s=0;s<=k[1];s++)for(int x=-A2+(s?2*k[2]:0);x<=B2+(s?2*k[3]:0);x+=2)if(!(k[4]&&x==0))el.push_back({x,s});
   mt19937 g(tr*77+a); if(tr)shuffle(el.begin()+1,el.end(),g); n=el.size()-1; map<pair<int,int>,int> id; for(int i=1;i<=n;i++)id[el[i]]=i;
   S s;s.a.assign(n+1,V());s.c=s.a;s.e.resize(n+1);s.len.assign(n+1,1);for(int x=0;x<=n;x++)s.e[x]=x;
   for(int i:{id[{e[0],e[1]}],id[{e[2],e[3]}]}){s.a[0].push_back(i);s.a[i].push_back(0);}
   for(int i=1;i<=n;i++)for(int j=0;2*j*j*j<=2*B2+4;j++){auto it=id.find({2*j*j*j-el[i].first,k[1]?1-el[i].second:0});if(it!=id.end()&&it->second>i){s.a[i].push_back(it->second);s.a[it->second].push_back(i);}}
   if(tr)for(auto&x:s.a)shuffle(x.begin(),x.end(),g);
   LIM=L0<<(tr/3);nodes=0;SOL.clear();bool dead=false;vector<int>q;for(int x=0;x<=n;x++){if(s.a[x].size()<2)dead=true;q.push_back(x);} bool r=!dead&&go(s,q); if(!r){ if(dead||nodes<=LIM){fprintf(stderr,"IMPOSSIBLE %d %d %d %d %d a %d b %d : %d %d %d %d\n",k[0],k[1],k[2],k[3],k[4],a,b,e[0],e[1],e[2],e[3]);break;}continue;}
   ok=true; vector<int16_t> o;int p=0,x=SOL[0][0];while(x){o.push_back(el[x].first*2+el[x].second);int y=SOL[x][0]==p?SOL[x][1]:SOL[x][0];p=x;x=y;} int32_t h[8]={k[0],k[1],k[2],k[3],k[4],a,b,(int)o.size()};fwrite(h,4,8,stdout);fwrite(o.data(),2,o.size(),stdout); }
  if(!ok)fprintf(stderr,"open %d %d %d %d %d a %d b %d : %d %d %d %d nodes %ld\n",k[0],k[1],k[2],k[3],k[4],a,b,e[0],e[1],e[2],e[3],nodes); }}
