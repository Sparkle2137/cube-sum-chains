# search side: explicit set = (kind,a,b) in the domain that no row derives; usage plan.py members domain children amax > ranges
import sys,collections
have=collections.defaultdict(list)
for l in open(sys.argv[1]):
    w=list(map(int,l.split()))
    if tuple(w[:5]) not in have[w[5]]: have[w[5]].append(tuple(w[:5]))
D={}
for l in open(sys.argv[2]):
    w=list(map(int,l.split())); D[tuple(w[:5]),w[5]]=w[6:]
def ind(k,a,b):
    if a>130: return b-a+(min(k[2],k[3]) if k[1] else 0)>=6
    r=D.get((k,a))
    if r is None: return False
    for i in range(0,len(r),2):
        if r[i]<=b and (r[i+1]<0 or b<=r[i+1]): return True
    return False
ST={int(l.split()[0]):int(l.split()[1]) for l in open('strip_start.txt')}
ch=collections.defaultdict(set)
for l in open(sys.argv[3]):
    w=list(map(int,l.split())); ch[tuple(w[:5]),w[5],w[6]].add((tuple(w[7:12]),w[12],w[13]))
def kids(k,a,b8):
    if a<356 or 1980<=a<=1996: return ch[k,a,b8],0
    r=1000+(a%8); return ch[k,r,b8],(a-r)//8
tot=0;out=[]
for a in range(-1,int(sys.argv[4])+1):
    for k in have[min(a,44)]:
        K=[kids(k,a,j) for j in range(8)]; assert all(x[0] for x in K),(k,a)
        cur=None; nm=len([0]);
        for b in range(max(a+4,5),5400):
            e=False
            if ind(k,a,b) and not(a>=44 and a>=ST.get(b-a+(min(k[2],k[3]) if k[1] else 0),10**9)):
                s,sh=K[b%8]
                e=not all(ind(k2,a2+sh,b//8+d) for k2,a2,d in s)
            if e:
                if cur and cur[1]==b-1: cur[1]=b
                else:
                    if cur: out.append((k,a,*cur))
                    cur=[b,b]
        if cur: out.append((k,a,*cur))
for k,a,l,h in out: print(*k,a,l,h)
