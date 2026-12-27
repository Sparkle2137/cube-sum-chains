# own check of the gluing rows: every piece is taken as the lift of the set described by (kind',a',b') from the formulas of Lemma 4,
# and the union of all lifted pieces is compared with the target as a disjoint union of arithmetic progressions, for two values of b.
import sys,collections
import os;Z=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/'
mem=collections.defaultdict(set);cub={2*k**3 for k in range(60)}
def rd(fn):
    d=collections.defaultdict(set)
    for l in open(Z+fn):
        w=list(map(int,l.split()));d[tuple(w[:5]),w[5]].add(frozenset([(w[6],w[7]),(w[8],w[9])]))
    return d
mem=rd('members.txt');top=rd('members_top.txt')
STAR=((0,1,1,1,1),frozenset([(6,0),(6,1)]))
def member(k,a,e):
    if a==248 and (k,e)==STAR:return False
    F=mem.get((k,min(a,44)),())
    return e in F or (k[1]==1 and k[2]==k[3]==0 and frozenset((v,1-s) for v,s in e) in F)
def sides(k,a,b): # doubled bounds per side
    h,sd,al,be,co=k
    r=[(-(2*a+h),2*b+h)]
    if sd:r.append((-(2*a+h)+2*al,2*b+h+2*be))
    return r
def child(k,a,b,q,s,c): # q doubled
    h,sd,al,be,co=k;A=[2*a+h,2*a+h-2*al*sd];B=[2*b+h,2*b+h+2*be*sd]
    if q:
        t=1-s if sd else s
        a1=(A[s]+q)//16;b1=(B[s]-q)//16;return (0,1,a1-(A[t]-q)//16,(B[t]+q)//16-b1),a1,b1
    f=(lambda x:x//16) if c==0 else (lambda x:(x-8)//16)
    a1=f(A[0]);b1=f(B[0])
    if not sd:return (c//4,0,0,0),a1,b1
    return (c//4,1,a1-f(A[1]),f(B[1])-b1),a1,b1
def lift(q,s,sd,v,t):
    if q==0:return 8*v,(t if sd else 0)
    return (8*v+q,s if sd else 0) if t==0 else (8*v-q,1-s if sd else 0)
def check(l,tgt,kids):
    hd,*st=l.split('|');w=list(map(int,hd.split()));k=tuple(w[:5]);a,t8=w[5],w[6];e=[(w[7],w[8]),(w[9],w[10])]
    assert frozenset(e) in tgt[k,min(a,44)],l
    h,sd,_,_,co=k;steps=[x.split() for x in st];seq=None
    for b in (t8+800,t8+1608):
        ap=collections.defaultdict(list);seq=[]
        def add(sideset,q,s):
            for (lo,hi,t,nz) in sideset:
                for lo1,hi1 in ([(lo,hi)] if not (nz and lo<=0<=hi) else [(lo,-2),(2,hi)]):
                    if lo1>hi1:continue
                    x,u=lift(q,s,sd,lo1,t);y,_=lift(q,s,sd,hi1,t);ap[u,x%16].append((x,y))
        for f in steps:
            q,s,c=int(f[0]),int(f[1]),int(f[2]);(h1,sd1,al1,be1),a1,b1=child(k,a,b,q,s,c)
            assert al1 in(0,1) and be1 in(0,1)
            if f[3]=='S':
                t=int(f[4]);assert h1==0 and a1>=0 and (t==0 or a1>=al1) and (q or not co);add([(0,0,t,0)],q,s)
                p=lift(q,s,sd,0,t);seq.append((p,p));continue
            strip=f[3]=='C' or (q==0 and c==0 and co)
            if strip and a1>=0:
                if a1>=1:k1=(0,sd1,al1,be1,1);a2=a1
                else:k1=(0,sd1,0,be1,0);a2=-1
            else:k1=(h1,sd1,al1,be1,0);a2=a1
            x=(int(f[4]),int(f[5]));y=(int(f[6]),int(f[7]))
            assert x!=y and member(k1,a2,frozenset([x,y])),('child',k1,a2,x,y,l)
            add([(lo,hi,t,k1[4]) for t,(lo,hi) in enumerate(sides(k1,a2,b1))],q,s)
            seq.append((lift(q,s,sd,*x),lift(q,s,sd,*y)))
            kids.add((*k,a,t8,*k1,a2,b1-(b-t8)//8))
        n=0
        for t,(lo,hi) in enumerate(sides(k,a,b)):
            for r in range(16):
                if (r-h)%2:continue
                x0=lo+((r-lo)%16);L=sorted(ap.pop((t,r),[]));want=x0
                for x,y in L:
                    if co and want==0:want=16
                    assert x==want,('cover',t,r,x,want,l);want=y+16
                if co and want==0:want=16
                assert want==x0+16*((hi-x0)//16+1) if hi>=x0 else not L,('end',l)
        assert not ap,l
    assert seq[0][0]==e[0] and seq[-1][1]==e[1],l
    for (_,u),(v,_) in zip(seq,seq[1:]):assert u[0]+v[0] in cub and (not sd or u[1]!=v[1]),l
    return k,a,t8,frozenset(e)
for fn,tgt,cf in (('rows.txt',mem,'children.txt'),('rows_top.txt',top,'children_top.txt')):
    kids=set();seen=set();n=0
    for l in open(Z+fn):seen.add(check(l,tgt,kids));n+=1
    given={tuple(map(int,l.split())) for l in open(Z+cf)}
    miss=[(k,x,t,sorted(e)) for (k,a),F in tgt.items() for x in ([a] if a<44 else [*range(44,356),*range(1000,1008),*range(1980,1997)]) for t in range(8) for e in F if (k,x,t,e) not in seen]
    print(fn,'rows ok',n,'children equal',kids==given,len(kids),'missing',miss,flush=True)
