// own checker of the base stream: bitmap instead of stamps, cube test by table of roots; writes the complete (kind,a,b) as ranges
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct{int k[6];int e[2][2];}M;static M mem[8000];static int nm;
typedef struct{int k[7];uint64_t m0,m1;int need;}R;static R*rs;static long nr,cap;
static int cmp(const void*x,const void*y){return memcmp(x,y,0)?0:({const int*a=((R*)x)->k,*b=((R*)y)->k;int r=0;for(int i=0;i<7&&!r;i++)r=(a[i]>b[i])-(a[i]<b[i]);r;});}
int main(int c,char**v){FILE*f=fopen(v[1],"r");M*m=mem;while(fscanf(f,"%d%d%d%d%d%d%d%d%d%d",m->k,m->k+1,m->k+2,m->k+3,m->k+4,m->k+5,&m->e[0][0],&m->e[0][1],&m->e[1][0],&m->e[1][1])==10)m++;nm=m-mem;
 static char cu[70000];for(int j=0;2*j*j*j<70000;j++)cu[2*j*j*j]=1;
 int32_t h[8];static int16_t p[70000];static uint64_t bm[2048];long paths=0,el=0;int l0=0,l1=0;int lk[6]={-9};
 while(fread(h,32,1,stdin)==1){int n=h[7];if(n<2||n>65000||fread(p,2,n,stdin)!=(size_t)n){puts("BAD record");return 1;}
  int hf=h[0],sd=h[1],al=h[2],be=h[3],co=h[4],a=h[5],b=h[6];
  long expect=(a+b+hf+1)-co; if(sd)expect+=(a-al+b+be+hf+1)-co; if(expect!=n){puts("BAD size");return 1;}
  memset(bm,0,sizeof bm);long pv=0;int ps=0;
  for(int i=0;i<n;i++){int s=p[i]&1,x=(p[i]-s)/2;if((x-hf)&1){puts("BAD parity");return 1;}
   int L=-(2*a+hf)+(s?2*al:0),H=2*b+hf+(s?2*be:0);if(x<L||x>H||(s&&!sd)||(co&&!x)){puts("BAD range");return 1;}
   unsigned q=(unsigned)(p[i]+65536)&131071;if(bm[q>>6]>>(q&63)&1){puts("BAD repeat");return 1;}bm[q>>6]|=1ull<<(q&63);
   if(i){long t=x+pv;if(t<0||!cu[t]||(sd&&s==ps)){puts("BAD sum");return 1;}}pv=x;ps=s;}
  int kk[6]={hf,sd,al,be,co,a<44?a:44};if(memcmp(kk,lk,24)){l0=0;while(l0<nm&&memcmp(mem[l0].k,kk,24))l0++;l1=l0;while(l1<nm&&!memcmp(mem[l1].k,kk,24))l1++;memcpy(lk,kk,24);}
  int e1[2]={(p[0]-(p[0]&1))/2,p[0]&1},e2[2]={(p[n-1]-(p[n-1]&1))/2,p[n-1]&1};int hit=-1;
  for(int i=l0;i<l1;i++)if((!memcmp(mem[i].e[0],e1,8)&&!memcmp(mem[i].e[1],e2,8))||(!memcmp(mem[i].e[0],e2,8)&&!memcmp(mem[i].e[1],e1,8)))hit=i-l0;
  if(hit<0||l1-l0>128){puts("BAD member");return 1;}
  R*r=nr?rs+nr-1:0;int key[7]={hf,sd,al,be,co,a,b};
  if(!r||memcmp(r->k,key,28)){if(nr==cap){cap=cap?2*cap:1<<16;rs=realloc(rs,cap*sizeof(R));}r=rs+nr++;memcpy(r->k,key,28);r->m0=r->m1=0;r->need=l1-l0;}
  if(hit<64)r->m0|=1ull<<hit;else r->m1|=1ull<<(hit-64);
  paths++;el+=n;}
 qsort(rs,nr,sizeof(R),cmp);FILE*o=fopen(v[2],"w");long full=0;int any=0,ck[7],hi=0;
 for(long i=0;i<nr;){R r=rs[i++];while(i<nr&&!memcmp(rs[i].k,r.k,28)){r.m0|=rs[i].m0;r.m1|=rs[i].m1;i++;}if(__builtin_popcountll(r.m0)+__builtin_popcountll(r.m1)!=r.need)continue;full++;
  if(any&&!memcmp(ck,r.k,24)&&r.k[6]==hi+1){hi++;continue;}if(any)fprintf(o,"%d %d %d %d %d %d %d %d\n",ck[0],ck[1],ck[2],ck[3],ck[4],ck[5],ck[6],hi);any=1;memcpy(ck,r.k,28);hi=ck[6];}
 if(any)fprintf(o,"%d %d %d %d %d %d %d %d\n",ck[0],ck[1],ck[2],ck[3],ck[4],ck[5],ck[6],hi);fclose(o);printf("own check: paths %ld elements %ld complete %ld\n",paths,el,full);}
