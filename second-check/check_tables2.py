"""Second checker for data/tables.txt, written separately from check_tables.py.
usage: python3 second-check/check_tables2.py data      (all numbers are doubled)"""
import sys
D=sys.argv[1]; fam={}
for l in open(D+'/family.txt'):
    if l[0]!='#': i,k,a,b=l.split(); fam[int(i)]=(k,int(a),int(b))
half=lambda k:k in'HBU'
def ground(k,n):   # doubled values, (side,val)
    r=lambda a,b:range(a,b+1,2)
    L,R={'A':(r(2,2*n),None),'H':(r(1,2*n-1),None),'D':(r(2,2*n),r(2,2*n)),'C':(r(0,2*n),r(2,2*n+2)),'Z':(r(0,2*n),r(2,2*n)),
     'B':(r(1,2*n-1),r(1,2*n-1)),'U':(r(1,2*n+1),r(1,2*n-1))}[k]
    return [(0,x) for x in L]+([(1,x) for x in R] if R is not None else [])
def ends(k,a,b):
    h=half(k); return (0,2*a+h),((1 if k in'CDB' else 0),2*b+h)
cubes={2*j**3 for j in range(1,60)}
rows={};bad=0
for l in open(D+'/tables.txt'):
    if l[0]=='#':continue
    p=l.split('|');fid,t,K=map(int,p[0].split());assert len(p)-1==K;rows[fid,t]=[x.split() for x in p[1:]]
assert set(rows)=={(i,t) for i in range(45) for t in range(8)}
for (fid,t),ps in rows.items():
    T,A,B=fam[fid];ns=T in'AH'
    for m in (12,13,40):           # every class boundary is linear (slope 8) in m
        els=[];js=[]
        for q in ps:
            if q[0]=='s': e=(0 if q[2]in'LP' else 1,int(q[1]));els.append(e);js.append((e,e));continue
            g,d,sh,sd,dr=int(q[0]),int(q[1]),int(q[2]),q[3],q[4];k,a,b=fam[g]
            assert d in(-1,0,1)
            s0=0 if sd in'LP' else 1
            if k in'AH':assert sh==0
            f=lambda e:((s0^e[0]),8*e[1]+(sh if e[0]==0 else -sh))
            els+=map(f,ground(k,m+d));u,v=map(f,ends(k,a,b));js.append((u,v) if dr=='+' else (v,u))
        if ns: els=[(0,x) for _,x in els]
        ok=sorted(els)==sorted(ground(T,8*m+t))
        for (_,(s1,x)),((s2,y),_) in zip(js,js[1:]): ok&=(x+y in cubes) and (ns or s1!=s2)
        E=[js[0][0],js[-1][1]];W=list(ends(T,A,B))
        if ns:E=[(0,x) for _,x in E]
        ok&=(E==W or E==W[::-1])
        bad+=not ok
print('rows',len(rows),'bad',bad); sys.exit(bad>0)
