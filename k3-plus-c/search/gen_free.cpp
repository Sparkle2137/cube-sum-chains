// rows of 1..n with sums k^3+c, free ends: usage gen_free list.txt > free.txt ; list: c n per line
#include "ham.h"
#include <atomic>
#include <thread>
#include <mutex>
int main(int c0,char**argv){ vector<pair<int,int>> J;{ifstream f(argv[1]);int c,n;while(f>>c>>n)J.push_back({c,n});} int nt=atoi(argv[2]);long IT=atol(argv[3]);atomic<size_t> nx(0);mutex mu;vector<thread> th;for(int t=0;t<nt;t++)th.emplace_back([&]{size_t j;while((j=nx++)<J.size()){auto[c,n]=J[j];G g;g.sided=false;for(int v=1;v<=n;v++){g.v2.push_back(2*v-c);g.sd.push_back(0);}g.adj.resize(n);for(int k=0;k*k*k+c<=2*n;k++)for(int x=1;x<=n;x++){int y=k*k*k+c-x;if(y!=x&&y>=1&&y<=n)g.adj[x-1].push_back(y-1);} vector<int> d1;bool dead=false;for(int i=0;i<n;i++){if(g.adj[i].empty())dead=true;if(g.adj[i].size()==1)d1.push_back(i);} vector<int> o; if(!dead&&d1.size()<=2)for(int z=0;z<60&&o.empty();z++){Solver S(g,j*77+z);
    // force the edges at vertices of degree 2 (and propagate simply)
    vector<vector<int>> a=g.adj; vector<array<int,2>> F(n,{-1,-1}); auto isend=[&](int i){return a[i].size()==1;}; bool ch=z%4!=3; int it=0; while(ch&&it++<50){ch=false; for(int i=0;i<n;i++)if(d1.size()==2&&a[i].size()==2){for(int y:a[i]){if(F[i][0]!=y&&F[i][1]!=y){(F[i][0]<0?F[i][0]:F[i][1])=y;(F[y][0]<0?F[y][0]:F[y][1])=i;ch=true;}}} for(int i=0;i<n;i++)if(d1.size()==2&&F[i][1]>=0&&a[i].size()>2){vector<int> b=a[i];for(int y:b)if(F[i][0]!=y&&F[i][1]!=y){a[i].erase(find(a[i].begin(),a[i].end(),y));a[y].erase(find(a[y].begin(),a[y].end(),i));}ch=true;}} if(d1.size()==2&&z%4!=3){bool ok=true;for(auto&f:F)if(f[0]>=n||f[1]>=n)ok=false;if(ok){S.F=F;S.hasF=true;}}
    o=S.solve(d1.size()>0?d1[0]:-1,d1.size()>1?d1[1]:-1,IT<<min(z/10,4));}
   ostringstream s;s<<c<<" "<<n;if(o.empty())s<<" OPEN";for(int x:o)s<<" "<<x+1;lock_guard<mutex> l(mu);cout<<s.str()<<"\n";}});for(auto&t:th)t.join();}
