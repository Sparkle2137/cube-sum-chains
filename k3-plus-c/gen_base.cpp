// Generator of the base paths. usage: gen_base members.txt ranges.txt shard nshards > stream   (not trusted; check_base checks the stream)
#include "ham.h"
#include "tour.h"
struct Mem{int v,s,v2,s2;}; typedef array<int,6> Key;
static G graph(int half,bool sided,int al,int be,bool cored,int a,int b){ G g;g.sided=sided;int A2=2*a+half,B2=2*b+half;auto add=[&](int lo,int hi,int s){for(int v=lo;v<=hi;v+=2){if(cored&&v==0)continue;g.id[{v,s}]=g.v2.size();g.v2.push_back(v);g.sd.push_back(s);}};add(-A2,B2,0);if(sided)add(-A2+2*al,B2+2*be,1);int N=g.v2.size();g.adj.resize(N);int mx=2*B2+4*be;unordered_map<long,int>h;for(int i=0;i<N;i++)h[g.v2[i]*2L+g.sd[i]]=i;for(int i=0;i<N;i++)for(long j=0;2*j*j*j<=mx;j++){auto it=h.find((2*j*j*j-g.v2[i])*2L+(sided?1-g.sd[i]:0));if(it!=h.end()&&it->second!=i)g.adj[i].push_back(it->second);}return g;}
int main(int c,char**argv){ map<Key,vector<Mem>> M; {ifstream f(argv[1]);Key k;Mem m;while(f>>k[0]>>k[1]>>k[2]>>k[3]>>k[4]>>k[5]>>m.v>>m.s>>m.v2>>m.s2)M[k].push_back(m);} int sh=atoi(argv[3]),ns=atoi(argv[4]); long LIM=c>5?atol(argv[5]):3000;
 vector<pair<Key,pair<int,int>>> J;{ifstream f(argv[2]);Key k;int l,h;while(f>>k[0]>>k[1]>>k[2]>>k[3]>>k[4]>>k[5]>>l>>h){for(int x=l;x<=h;x+=1000)J.push_back({k,{x,min(h,x+999)}});}}
 vector<int16_t> buf; long np=0,cold=0,miss=0; auto T0=time(0);
 for(size_t j=0;j<J.size();j++)if((int)(j%ns)==sh){ auto&k=J[j].first;int lo=J[j].second.first,hi=J[j].second.second; Key km=k; if(k[5]>=44)km[5]=44; vector<Mem> F=M[km]; if(F.empty()){fprintf(stderr,"no members\n");return 1;}
  // order: share ends between successive members
  {vector<Mem> O;vector<char> u(F.size(),0);int cur=0;for(size_t n=0;n<F.size();n++){u[cur]=1;O.push_back(F[cur]);int bs=-1,bi=-1;for(size_t i=0;i<F.size();i++)if(!u[i]){auto&p=F[cur];auto&q=F[i];int sc=0;if((p.v==q.v&&p.s==q.s)||(p.v2==q.v2&&p.s2==q.s2)||(p.v==q.v2&&p.s==q.s2)||(p.v2==q.v&&p.s2==q.s))sc=1;if(sc>bs)bs=sc,bi=i;}if(bi<0)break;cur=bi;}F=O;}
  bool rv=false; Tour t; t.init(k[0],k[1],k[2],k[3],k[4],k[5],hi,j*7919+11); for(auto&m:F){t.ex[t.mkid(m.v,m.s)]=1;t.ex[t.mkid(m.v2,m.s2)]=1;} for(int v=-40;v<=40;v++)if(((v^k[0])&1)==0)for(int s=0;s<=k[1];s++)if(v>=t.lw[s]&&v<=2*lo)t.ex[t.mkid(v,s)]=1;
  bool live=false; for(int b=lo;b<=hi;b++){ if(live){ if(!t.grow(b,LIM*3))live=false;} 
   for(size_t w=0;w<F.size();w++){auto&m=F[rv?F.size()-1-w:w]; int s=t.mkid(m.v,m.s),e=t.mkid(m.v2,m.s2); if(live&&!t.ends(s,e,LIM))live=false;
     if(!live){ cold++; bool y=false; G g=graph(k[0],k[1],k[2],k[3],k[4],k[5],b); for(int q=0;q<2&&!y;q++){Solver S(g,j*31+b*7+w+q*1000003);auto o=S.solve(g.find(m.v,m.s),g.find(m.v2,m.s2),30000L); if(o.empty())continue;y=true;t.setb(b);t.seq.clear();for(int x:o)t.seq.push_back(t.mkid(g.v2[x],g.sd[x]));t.seq.push_back(t.D);t.M=t.seq.size();for(int i=0;i<t.M;i++)t.pos[t.seq[i]]=i;t.S=s;t.T=e;live=t.reduce();if(live)live=t.fixall(LIM*3);if(!live){}
          if(!live){ // output the cold path itself
            t.seq.clear();for(int x:o)t.seq.push_back(t.mkid(g.v2[x],g.sd[x]));t.seq.push_back(t.D);t.M=t.seq.size();for(int i=0;i<t.M;i++)t.pos[t.seq[i]]=i;} }
        if(!y){miss++;fprintf(stderr,"missing %d %d %d %d %d %d b %d : %d %d %d %d\n",k[0],k[1],k[2],k[3],k[4],k[5],b,m.v,m.s,m.v2,m.s2);continue;} }
     np++; int32_t h[8]={k[0],k[1],k[2],k[3],k[4],k[5],b,t.M-1}; buf.resize(t.M-1);int p=t.pos[t.D];for(int i=0;i<t.M-1;i++){if(++p==t.M)p=0;int x=t.seq[p];buf[i]=t.val(x)*2+t.sid(x);} fwrite(h,4,8,stdout);fwrite(buf.data(),2,buf.size(),stdout); } rv=!rv; } 
  if(j/ns%50==0)fprintf(stderr,"shard %d job %zu/%zu paths %ld cold %ld miss %ld [%lds]\n",sh,j,J.size(),np,cold,miss,time(0)-T0); }
 fprintf(stderr,"shard %d END paths %ld cold %ld miss %ld [%lds]\n",sh,np,cold,miss,time(0)-T0); }
