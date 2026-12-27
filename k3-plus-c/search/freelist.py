import sys
D={}
for l in open('domain.txt'):
    w=list(map(int,l.split())); D[tuple(w[:5]),w[5]]=w[6:]
def ind(k,a,b):
    r=D.get((k,a),[])
    return any(r[i]<=b and (r[i+1]<0 or b<=r[i+1]) for i in range(0,len(r),2))
tot=0
for c in range(0,274):
    N=385 if c<=40 else 295 if c<=77 else 217 if c<=89 else c+1
    h=c%2; a=(c-3)//2 if h else c//2-1
    for n in range(N,1000):
        b=n-c//2-h
        if a>130: 
            if n-c+1>=6: break
        elif ind((h,0,0,0,0),a,b) or ind((0,0,0,0,1),a,b) and not h: continue
        print(c,n)
