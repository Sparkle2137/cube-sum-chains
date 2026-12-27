// splits circles.bin into K files c_0..c_{K-1} (steps) and c_K (last row only).  usage: split circles.bin outdir b_0 b_1 ... b_K   (b_0 = n0, b_K = n1)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
using namespace std; int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); auto rd=[&](int k){unsigned long long x=0;for(int i=0;i<k;i++)x|=(unsigned long long)fgetc(f)<<(8*i);return x;}; unsigned n0=rd(4),n1=rd(4); vector<unsigned> b; for(int i=3;i<c;i++)b.push_back(atoi(v[i])); if(b[0]!=n0||b.back()!=n1){puts("bounds");return 1;} vector<unsigned> P(n0),Q; for(auto&x:P)x=rd(2); FILE*o=0; size_t j=0; auto w=[&](unsigned long long x,int k){for(int i=0;i<k;i++)fputc(x>>(8*i)&255,o);};
 for(unsigned n=n0;;n++){ if(n==b[j]){ if(o)fclose(o); o=fopen((string(v[2])+"/c_"+to_string(j)+".bin").c_str(),"wb"); w(n,4);w(j+1<b.size()?b[j+1]:n,4); for(unsigned x:P)w(x,2); j++; } if(n==n1)break; unsigned k=rd(2); w(k,2); P.push_back(n+1); Q.clear(); while(k--){ unsigned long long s=rd(5); w(s,5); unsigned a=s&65535,l=s>>16&65535,r=s>>32; for(unsigned i=0;i<l;i++)Q.push_back(P[r?a+l-1-i:a+i]); } P=Q; } fclose(o); }
