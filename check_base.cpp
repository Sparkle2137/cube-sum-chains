// Independent checker of the base certificates (shares no code with the generator).
// usage: check_base family.txt certdir n0 n1 [id]      build: g++ -O2 -o check_base check_base.cpp
// For every family entry (type,a,b) and every n in [n0,n1] it reconstructs the whole path and checks: starts at a, ends at b,
// every element of the ground set visited exactly once, neighbours on opposite sides (types with sides), neighbour sum = root^3.
// File: u16 n1, u16 count, u16 first vertex code, (count-1) bytes = cube roots of successive neighbour sums;
// then for n=n1-1,...,n0: u16 k and k records (u16 vertex code, u8 root) = new cube root of the step leaving that vertex.
// vertex code = index + 16384*(side R); index i means the number i (types A,C,Z,D) or i+1/2 (types H,B,U).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
typedef unsigned char u8; typedef std::vector<u8> Buf;
static void die(const char*m,int id,int n){ printf("FAIL id %d n %d: %s\n",id,n,m); exit(1); }
int main(int argc,char**argv){
  if(argc<5) return 2; int N0=atoi(argv[3]),N1=atoi(argv[4]),only=argc>5?atoi(argv[5]):-1; FILE*f=fopen(argv[1],"r"); char line[1000]; long long paths=0,steps=0; int files=0;
  while(fgets(line,1000,f)){ if(line[0]=='#')continue; int id,a,b; char ty; if(sscanf(line,"%d %c %d %d",&id,&ty,&a,&b)!=4) die("family line",-1,0); if(only>=0&&id!=only)continue;
    std::string fn=std::string(argv[2])+"/base_"+std::to_string(id)+".bin"; FILE*g=fopen(fn.c_str(),"rb"); if(!g) die("missing file",id,0); Buf B; int ch; while((ch=fgetc(g))!=EOF)B.push_back((u8)ch); fclose(g); size_t p=0;
    auto r8=[&]()->int{ if(p>=B.size())die("short file",id,0); return B[p++]; }; auto r16=[&]()->int{ int x=r8(); return x+256*r8(); };
    const bool half=strchr("HBU",ty)!=0, sided=strchr("CZDBU",ty)!=0; const int endside=strchr("CDB",ty)!=0; const int add=half?1:0; // number*2 = 2*index+add
    auto range=[&](int n,int side,int&lo,int&hi){ // index range
      switch(ty){ case 'A': case 'D': lo=1;hi=n;break; case 'H': case 'B': lo=0;hi=n-1;break; case 'U': lo=0;hi=side?n-1:n;break; case 'C': lo=side?1:0;hi=side?n+1:n;break; case 'Z': lo=side?1:0;hi=n;break; default: die("type",id,0);} };
    std::vector<u8> root(32768,0); std::vector<int> seen(32768,0); int stamp=0;
    auto next=[&](int code,int r)->int{ int side=code>>14,i=code&16383; int j=2*r*r*r-(2*i+add); j=(j-add); if(j<0||j%2) return -1; j/=2; if(j>16383)return -1; return j+16384*(sided?1-side:0); };
    if(r16()!=N1) die("n1",id,N1); int cnt=r16(); int c=r16(); if(c!=a) die("first vertex",id,N1); for(int k=0;k<cnt-1;k++){ int r=r8(); root[c]=(u8)r; c=next(c,r); if(c<0)die("bad step",id,N1); }
    for(int n=N1;n>=N0;n--){ if(n<N1){ int k=r16(); while(k--){ int v=r16(); if(v>32767)die("code",id,n); root[v]=(u8)r8(); } }
      int lo[2],hi[2]; range(n,0,lo[0],hi[0]); range(n,1,lo[1],hi[1]); int total=hi[0]-lo[0]+1+(sided?hi[1]-lo[1]+1:0); int last=b+16384*endside; stamp++; int x=a; 
      for(int k=1;;k++){ if(x<0)die("no such number",id,n); int s=x>>14,i=x&16383; if(i<lo[s]||i>hi[s])die("out of range",id,n); if(seen[x]==stamp)die("repeat",id,n); seen[x]=stamp; steps++; if(k==total){ if(x!=last)die("wrong end",id,n); break; } if(root[x]==0)die("no root",id,n); x=next(x,root[x]); }
      paths++; }
    if(p!=B.size())die("trailing bytes",id,0); files++; }
  printf("files %d, paths %lld (n=%d..%d), vertices visited %lld: ALL OK\n",files,paths,N0,N1,steps); return 0; }
