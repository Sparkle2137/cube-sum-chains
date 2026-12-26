// Second checker for data/base, written separately from check_base.cpp. All numbers are doubled.
// build: gcc -O2 -o check_base2 second-check/check_base2.c      usage: ./check_base2 data
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define DIE(...) do{printf(__VA_ARGS__);puts("");exit(1);}while(0)
static unsigned char *B;static long P,L;static int r8(){if(P>=L)DIE("eof");return B[P++];}static int r16(){int a=r8();return a|r8()<<8;}
// lo/hi doubled for kind,side
static void rng(char k,int n,int s,int*lo,int*hi){switch(k){case'A':*lo=2;*hi=2*n;break;case'H':*lo=1;*hi=2*n-1;break;case'D':*lo=2;*hi=2*n;break;
 case'C':*lo=s?2:0;*hi=s?2*n+2:2*n;break;case'Z':*lo=s?2:0;*hi=2*n;break;case'B':*lo=1;*hi=2*n-1;break;case'U':*lo=1;*hi=s?2*n-1:2*n+1;break;default:DIE("kind");}}
int main(int c,char**v){char fn[500];long tot=0,el=0;static int root[2][20000];static int seen[2][20000];int st=0;sprintf(fn,"%s/family.txt",v[1]);FILE*f=fopen(fn,"r");char ln[500];
while(fgets(ln,500,f)){if(*ln=='#')continue;int id,a,b;char k;if(sscanf(ln,"%d %c %d %d",&id,&k,&a,&b)!=4)DIE("fam");int half=k=='H'||k=='B'||k=='U',sd=k!='A'&&k!='H',es=(k=='C'||k=='D'||k=='B');
 sprintf(fn,"%s/base/base_%d.bin",v[1],id);FILE*g=fopen(fn,"rb");B=malloc(1<<24);L=fread(B,1,1<<24,g);fclose(g);P=0;memset(root,0,sizeof root);
 int n1=r16(),cnt=r16(),fv=r16();if(n1!=8003||fv!=a)DIE("hdr %d",id);int s=0,x=2*a+half;for(int i=0;i<cnt-1;i++){int r=r8();root[s][x]=r;x=2*r*r*r-x;if(x<0||x>=20000)DIE("rng");if(sd)s^=1;}
 for(int n=n1;n>=1000;n--){if(n<n1){int q=r16();while(q--){int cd=r16(),r=r8();root[cd>>14&1][2*(cd&16383)+half]=r;}}
  int lo[2],hi[2];rng(k,n,0,lo,hi);rng(k,n,1,lo+1,hi+1);int need=(hi[0]-lo[0])/2+1+(sd?(hi[1]-lo[1])/2+1:0);st++;s=0;x=2*a+half;int m=0,ps=0,px=0;
  for(;;){if(x<lo[s]||x>hi[s]||((x-lo[s])&1)||seen[s][x]==st)DIE("bad id%d n%d",id,n);seen[s][x]=st;m++;px=x;ps=s;if(m==need)break;int r=root[s][x];if(r<1)DIE("root");x=2*r*r*r-x;if(sd)s^=1;if(x<0)DIE("neg");}
  if(px!=2*b+half||ps!=es)DIE("end id%d n%d",id,n);tot++;el+=m;}
 if(P!=L)DIE("tail");free(B);}
printf("paths %ld elements %ld OK\n",tot,el);}
