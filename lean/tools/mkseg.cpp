// Turns the base certificates into "surgery" certificates: the path of size n+1 as a rearrangement of slices of the path of size n.
// usage: mkseg family.txt basedir outdir n0 [id]
// output seg_<id>.bin: u32 N, N x u16 codes of the path for n0 (code = 4*index+2*half+side), then for n=n0..n1-1: u16 K, K x u32 field = a + 2^15*len + 2^30*reversed
#include <cstdio>
#include <vector>
#include <string>
#include <cstring>
#include <cstdlib>
using namespace std; typedef unsigned char u8;
int main(int c,char**v){ FILE*f=fopen(v[1],"r"); char line[1000]; int n0=atoi(v[4]),only=c>5?atoi(v[5]):-1;
 while(fgets(line,1000,f)){ if(line[0]=='#')continue; int id,a,b;char ty; sscanf(line,"%d %c %d %d",&id,&ty,&a,&b); if(only>=0&&id!=only)continue;
 string fn=string(v[2])+"/base_"+to_string(id)+".bin"; FILE*g=fopen(fn.c_str(),"rb"); vector<u8>B; int ch; while((ch=fgetc(g))!=EOF)B.push_back(ch); fclose(g); size_t p=0; auto r16=[&]{int x=B[p]+256*B[p+1];p+=2;return x;};
 bool half=strchr("HBU",ty),sided=strchr("CZDBU",ty); int add=half; vector<int> root(32768,0); auto next=[&](int x,int r){int s=x>>14,i=x&16383; int j=(2*r*r*r-2*i-2*add)/2; return j+16384*(sided?1-s:0);};
 int N1=r16(),n=r16(),st=r16(); int x=st; for(int k=0;k<n-1;k++){root[x]=B[p++]; x=next(x,root[x]);} int last=x;
 auto walk=[&]{vector<int>P;int x=st;P.push_back(x);while(x!=last){x=next(x,root[x]);P.push_back(x);}return P;};
 vector<vector<int>> all(N1+1); all[N1]=walk();
 for(int n=N1-1;n>=n0;n--){int k=r16();while(k--){int w=r16();root[w]=B[p++];} all[n]=walk();}
 FILE*o=fopen((string(v[3])+"/seg_"+to_string(id)+".bin").c_str(),"wb");
 auto w32=[&](unsigned x){for(int i=0;i<4;i++)fputc(x>>(8*i)&255,o);}; auto w16=[&](unsigned x){for(int i=0;i<2;i++)fputc(x>>(8*i)&255,o);};
 w32(all[n0].size()); for(int e:all[n0]){ w16(4*(e&16383)+2*add+(e>>14)); }
 for(int n=n0;n<N1;n++){ vector<int> Q=all[n]; vector<int> pq(32768,-1); for(size_t i=0;i<Q.size();i++)pq[Q[i]]=i; int N=Q.size(); vector<int>&P=all[n+1];
  // new elements: L then R
  vector<int> nw; for(int e:P) if(pq[e]<0) nw.push_back(e); if(nw.size()!=(sided?2u:1u)){printf("bad new\n");return 1;} if(sided&&nw[0]>nw[1])swap(nw[0],nw[1]); for(size_t i=0;i<nw.size();i++)pq[nw[i]]=N+i;
  vector<unsigned> F; size_t i=0; while(i<P.size()){ int s=pq[P[i]]; size_t j=i+1; int d=0; if(s<N) while(j<P.size()){ int t=pq[P[j]]; if(t>=N)break; int e=t-pq[P[j-1]]; if(abs(e)!=1||(d&&e!=d))break; d=e; j++; } int l=j-i; int a=d<0?s-l+1:s; F.push_back(a+(l<<15)+((d<0?1u:0u)<<30)); i=j; }
  w16(F.size()); for(unsigned q:F)w32(q); }
 fclose(o); } }
