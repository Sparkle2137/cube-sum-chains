#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
struct Rng{u64 s;Rng(u64 x=1):s(x*0x9E3779B97F4A7C15ull+12345){} inline u64 n(){s^=s<<13;s^=s>>7;s^=s<<17;return s;} inline unsigned r(unsigned k){return (unsigned)(((n()>>32)*(u64)k)>>32);} };
// doubled coordinates: element = (v2 = 2*value, side 0/1 or -1)
struct G{ vector<int> v2, sd; vector<vector<int>> adj; map<pair<int,int>,int> id; bool sided;
 int find(int v,int s)const{auto it=id.find({v,s});return it==id.end()?-1:it->second;}
};
// sets given by doubled bounds [lo,hi] step 2 for each side
static G build(bool sided,int loL,int hiL,int loR,int hiR){ G g; g.sided=sided; auto add=[&](int lo,int hi,int s){for(int v=lo;v<=hi;v+=2){g.id[{v,s}]=g.v2.size();g.v2.push_back(v);g.sd.push_back(s);}};
 add(loL,hiL,0); if(sided)add(loR,hiR,1); int N=g.v2.size(); g.adj.resize(N);
 auto idx=[&](int v,int s)->int{ if(s==0){ if(v<loL||v>hiL)return -1; return (v-loL)/2;} if(v<loR||v>hiR)return -1; return (hiL-loL)/2+1+(v-loR)/2;};
 int mx=max(hiL,sided?hiR:hiL)*2;
 for(int i=0;i<N;i++) for(long j=0;2*j*j*j<=mx;j++){ int w=2*j*j*j-g.v2[i]; int k=idx(w,sided?1-g.sd[i]:0); if(k>=0&&k!=i)g.adj[i].push_back(k);}
 return g;}
// find Hamiltonian path; s,t = -1 for free ends. forced: partner lists f1,f2 (-1 none)
struct Solver{ const G&g; int N; Rng rng; vector<int> seq,pos; vector<char> dummy; vector<array<int,2>> F; bool hasF=false;
 Solver(const G&g_,u64 seed):g(g_),N(g_.v2.size()),rng(seed){F.assign(N,{-1,-1});}
 vector<unordered_set<int>> dum;
 static inline bool isc(int s2){ if(s2<0||(s2&1))return false; int s=s2/2; int r=(int)llround(cbrt((double)s)); return r*r*r==s;}
 unordered_set<long> A; bool useA=false; void setA(){useA=true;for(int i=0;i<N;i++)for(int j:g.adj[i])A.insert((long)i*N+j);}
 inline bool ok(int x,int y)const{ // x,y vertex; N = dummy vertex adjacent to all
   if(x>=N||y>=N) return true; if(useA) return forced(x,y)||A.count((long)x*N+y); if(g.sided&&g.sd[x]==g.sd[y])return false; return isc(g.v2[x]+g.v2[y]);}
 inline bool forced(int x,int y)const{ return hasF&&x<N&&(F[x][0]==y||F[x][1]==y);}
 // sequence circular: use dummy vertex N joined to s and t (forced) or free
 vector<int> solve(int s,int t,long maxit){
   // linear array with seq[0]=dummy ... circular
   int M=N+1; vector<int> init; vector<char> used(M,0);
   // greedy initial: walk along forced chains
   seq.clear(); 
   auto chainfrom=[&](int x){ // emit chain beginning at x (x is chain end)
     int p=-1; while(x>=0&&!used[x]){used[x]=1;seq.push_back(x);int nx=-1;for(int q:F[x])if(q>=0&&q!=p&&!used[q])nx=q;p=x;x=nx;}};
   auto deg=[&](int x){return (F[x][0]>=0)+(F[x][1]>=0);};
   seq.push_back(N);used[N]=1;
   if(s>=0) chainfrom(s);
   if(t>=0) used[t]=1;
   int cur=s>=0?seq.back():(int)rng.r(N);
   if(s<0){ while((t==cur)||deg(cur)==2)cur=rng.r(N); chainfrom(cur);cur=seq.back();}
   int rem=N-(int)seq.size()+1-(t>=0); 
   vector<int> order(N);iota(order.begin(),order.end(),0);for(int i=N-1;i>0;i--)swap(order[i],order[rng.r(i+1)]); size_t op=0;
   while((int)seq.size()<M-(t>=0)){ cur=seq.back(); int best=-1,bd=1e9; for(int y:g.adj[cur])if(!used[y]&&deg(y)<2){int d=0;for(int z:g.adj[y])d+=!used[z]; d=d*8+rng.r(8); if(d<bd){bd=d;best=y;}}
     if(best<0){ while(op<order.size()&&(used[order[op]]||deg(order[op])==2))op++; if(op>=order.size())return {}; best=order[op];}
     chainfrom(best);}
   if(t>=0)seq.push_back(t);
   pos.assign(M,0);for(int i=0;i<M;i++)pos[seq[i]]=i;
   auto good=[&](int i){int x=seq[i],y=seq[i+1<M?i+1:0]; if(x==N){return s<0||y==s;} if(y==N){return t<0||x==t;} return ok(x,y);};
   vector<int> bad; for(int i=0;i<M;i++)if(!good(i))bad.push_back(i);
   auto rev=[&](int i,int j){ // reverse circular segment i..j inclusive (positions, i to j going forward)
      int len=j-i; if(len<0)len+=M; len++; if(2*len>M){int ni=j+1,nj=i-1; if(ni>=M)ni-=M; if(nj<0)nj+=M; i=ni;j=nj;len=M-len;}
      for(int k=0;k<len/2;k++){ int a=seq[i],b=seq[j]; seq[i]=b;pos[b]=i;seq[j]=a;pos[a]=j; if(++i>=M)i=0; if(--j<0)j=M-1;} };
   // process bads by edges: keep list of bad edges as pairs of vertices
   vector<pair<int,int>> be; for(int i:bad)be.push_back({seq[i],seq[i+1<M?i+1:0]});
   auto good2=[&](int x,int y){ if(x==N)return s<0?(t<0||y!=-1):(y==s||y==t); if(y==N)return t<0&&s<0?true:(x==s||x==t); return ok(x,y);};
   long it=0; 
   while(!be.empty()){ if(++it>maxit)return {}; int bi=rng.r(be.size()); auto [x,y]=be[bi]; if(rng.r(2))swap(x,y);
     // orient so that y = succ(x) or pred(x)
     int px=pos[x]; bool fwd=(seq[px+1<M?px+1:0]==y);
     // choose z neighbour of x
     int z; if(x==N){ if(s<0||t<0){z=rng.r(N);} else {z= rng.r(2)?s:t;} }
     else { int d=g.adj[x].size(); bool e=(s<0||x==s||x==t); int k=rng.r(d+(e?1:0)); z=k<d?g.adj[x][k]:N; if((x==s||x==t)&&s>=0&&k<d&&false)z=N; }
     if(z==y||z==x)continue; if(!good2(x,z))continue;
     int pz=pos[z]; 
     if(fwd){ int w=seq[pz+1<M?pz+1:0]; if(w==x)continue; if(forced(z,w))continue; bool wasbad=!good2(z,w);
        bool gnew=good2(y,w);
        if(!wasbad&&!gnew){} 
        // reverse y..z
        rev(pos[y],pz);
        // edges removed: (x,y),(z,w); added (x,z),(y,w)
        be[bi]=be.back();be.pop_back(); if(wasbad){for(size_t q=0;q<be.size();q++)if((be[q].first==z&&be[q].second==w)||(be[q].first==w&&be[q].second==z)){be[q]=be.back();be.pop_back();break;}}
        if(!gnew)be.push_back({y,w});
     } else { int w=seq[pz?pz-1:M-1]; if(w==x)continue; if(forced(z,w))continue; bool wasbad=!good2(z,w); bool gnew=good2(y,w);
        rev(pz,pos[y]);
        be[bi]=be.back();be.pop_back(); if(wasbad){for(size_t q=0;q<be.size();q++)if((be[q].first==z&&be[q].second==w)||(be[q].first==w&&be[q].second==z)){be[q]=be.back();be.pop_back();break;}}
        if(!gnew)be.push_back({y,w});
     }
   }
   // rotate to start after dummy
   vector<int> out; int p=pos[N]; for(int k=1;k<M;k++)out.push_back(seq[(p+k)%M]);
   if(s>=0&&out[0]!=s)reverse(out.begin(),out.end());
   // verify
   vector<char> sn(N,0); for(int k=0;k<N;k++){if(sn[out[k]])abort();sn[out[k]]=1; if(k&&!ok(out[k-1],out[k])){fprintf(stderr,"verify fail\n");abort();}}
   if(s>=0&&out[0]!=s)abort(); if(t>=0&&out.back()!=t&&out[0]!=t)abort();
   if(hasF){vector<int> p2(N);for(int k=0;k<N;k++)p2[out[k]]=k;for(int x=0;x<N;x++)for(int q:F[x])if(q>=0&&abs(p2[x]-p2[q])!=1)abort();}
   return out;}
};
