// Checker for the base paths (shares no code with the generator).
// usage: check_base members.txt ranges.txt report.txt < stream
// Stream: records of 8 int32 (half sided al be cored a b n) followed by n int16 codes 2*(2*value)+side.
// Sets (values doubled in the code): L = [-A, B], R = [-A+al, B+be] with A = a + half/2, B = b + half/2; cored: 0 removed.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <array>
#include <vector>
#include <fstream>
using namespace std;
typedef array<int,6> Kind; typedef array<int,2> Pair;
int main(int argc,char**argv){
  map<Kind,map<Pair,int>> members; Kind k; int v,s,v2,s2;
  { ifstream f(argv[1]); while(f>>k[0]>>k[1]>>k[2]>>k[3]>>k[4]>>k[5]>>v>>s>>v2>>s2){ int x=2*v+s,y=2*v2+s2; int i=members[k].size(); if(x>y)swap(x,y); members[k].emplace(Pair{x,y},i);} }
  vector<bool> cube(100000,false); for(long j=0;2*j*j*j<100000;j++)cube[2*j*j*j]=true;
  map<pair<Kind,int>,vector<bool>> seen; map<pair<Kind,int>,int> cnt;
  vector<int> stamp(1<<16,0); int now=0; vector<int16_t> p; int32_t h[8]; long good=0,elements=0;
  while(fread(h,4,8,stdin)==8){
    int half=h[0],sided=h[1],al=h[2],be=h[3],cored=h[4],a=h[5],b=h[6],n=h[7];
    p.resize(n); if((int)fread(p.data(),2,n,stdin)!=n){puts("stream ends inside a record; this record is ignored");break;}
    int lo[2]={-(2*a+half),-(2*a+half)+2*al},hi[2]={2*b+half,2*b+half+2*be};
    int size=(hi[0]-lo[0])/2+1-cored+(sided?(hi[1]-lo[1])/2+1-cored:0);
    bool ok=(n==size); now++;
    for(int i=0;i<n&&ok;i++){ int c=p[i],side=c&1,val=(c-side)/2; // val = doubled value
      ok = (sided||side==0) && val>=lo[side] && val<=hi[side] && ((val-half)%2==0) && !(cored&&val==0) && stamp[c+32768]!=now;
      stamp[c+32768]=now;
      if(ok&&i){ int d=p[i-1],t=(d-(d&1))/2+val; ok = t>=0 && cube[t] && (!sided||(d&1)!=side); } }
    if(ok){ Kind q={half,sided,al,be,cored,a<44?a:44}; int x=p[0],y=p[n-1]; if(x>y)swap(x,y);
      auto f=members.find(q); if(f==members.end()){puts("unknown kind");return 1;}
      auto g=f->second.find(Pair{x,y}); if(g==f->second.end())ok=false;
      else { Kind r={half,sided,al,be,cored,a}; auto&w=seen[{r,b}]; if(w.empty())w.resize(f->second.size(),false); if(!w[g->second]){w[g->second]=true; if(++cnt[{r,b}]==(int)w.size())w.shrink_to_fit();} } }
    if(!ok){printf("BAD path half %d sided %d al %d be %d cored %d a %d b %d\n",half,sided,al,be,cored,a,b);return 1;}
    good++; elements+=n; }
  FILE*o=fopen(argv[3],"w"); long full=0; // list the complete (kind,a,b) as ranges
  Kind ck{};int l=0,r=-1;bool any=false; auto flush=[&]{if(any)fprintf(o,"%d %d %d %d %d %d %d %d\n",ck[0],ck[1],ck[2],ck[3],ck[4],ck[5],l,r);};
  for(auto&[key,c]:cnt){ Kind q=key.first; if(q[5]>44)q[5]=44; if(c!=(int)members[q].size())continue; full++; if(any&&ck==key.first&&key.second==r+1){r++;continue;} flush();any=true;ck=key.first;l=r=key.second;} flush(); fclose(o);
  printf("paths ok %ld elements %ld complete sets %ld of %zu\n",good,elements,full,cnt.size()); }
