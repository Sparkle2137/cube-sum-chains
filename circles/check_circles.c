// Checks the explicit circles for n = 1000, ..., 64030 stored in lean/cert/c_0.bin ... c_15.bin, from the definition.
// build: gcc -O2 -o check_circles circles/check_circles.c      usage: ./check_circles lean/cert
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char*b;static long p,L;static unsigned g(int k){unsigned r=0;if(p+k>L){puts("eof");exit(1);}for(int i=0;i<k;i++)r|=(unsigned)b[p+i]<<(8*i);p+=k;return r;}
static char cube[200000];static unsigned short a[70000],t[70000],prev[70000];static int seen[70000];
int main(int c,char**v){for(int k=1;k*k*k<200000;k++)cube[k*k*k]=1;long cnt=0,sums=0;int st=0,expect=1000,pn=0;
 for(int f=0;f<16;f++){char fn[400];sprintf(fn,"%s/c_%d.bin",v[1],f);FILE*q=fopen(fn,"rb");b=malloc(1<<24);L=fread(b,1,1<<24,q);fclose(q);p=0;
  int n=g(4),n1=g(4);for(int i=0;i<n;i++)a[i]=g(2);
  if(n!=expect){printf("gap %d %d\n",n,expect);return 1;} if(f&&memcmp(a,prev,2*n)){puts("chain break");return 1;}
  for(;;){ if(!(f&&n==expect&&pn)||n!=pn){st++;int m=0;for(int i=0;i<n;i++){int x=a[i];if(x<1||x>n||seen[x]==st){printf("bad elem n=%d\n",n);return 1;}seen[x]=st;m++;if(!cube[x+a[(i+1)%n]]){printf("bad sum n=%d\n",n);return 1;}}cnt++;sums+=n;}
   if(n==n1)break; a[n]=n+1;n++;int k=g(2),m=0;while(k--){int s=g(2),l=g(2),r=g(1);if(s+l>n||m+l>n){puts("slice");return 1;}for(int i=0;i<l;i++)t[m++]=r?a[s+l-1-i]:a[s+i];}if(m!=n){puts("len");return 1;}memcpy(a,t,2*n);}
  if(p!=L){puts("tail");return 1;}memcpy(prev,a,2*n);pn=n;expect=n;free(b);}
 printf("circles %ld, sums %ld, last size %d: OK\n",cnt,sums,pn);}
