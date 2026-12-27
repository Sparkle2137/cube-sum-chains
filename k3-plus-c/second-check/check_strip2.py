# builds the pumped path of Lemma 8 for j=1..3 explicitly (as in its proof) and checks it from the definition
# needs strip.txt and strip_free.txt (xz -dk).   usage: python3 check_strip2.py part 2,  part = 0, 1
import sys
import os;Z=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';cub={2*k**3 for k in range(80)}
def test(l,J):
    hd,p1,p2,pt=l.split('|');mem,h,sd,al,be,co,m,a,p,T1,T2=map(int,hd.split()[1:])
    P=[[tuple(map(int,x.split()))[i:i+2] for i in range(0,2*p,2)] for x in (p1,p2)]
    path=[divmod(int(x),2) for x in pt.split()];E={frozenset(x) for x in zip(path,path[1:])}
    lo,hi=2*T1,2*T2+h
    def strand(hi2):
        W=set()
        for t in range(1+sd):
            pat=P[0] if (not sd or t==1) else P[1]
            for u in range(lo,hi2+1):
                if (u-h)%2:continue
                for s in pat[((u-h)//2)%p]:
                    w=u-2*s
                    if lo<=w<=hi2:W.add(frozenset(((u,t),(-w,1-t if sd else 0))))
        return W
    W0=strand(hi);assert W0<=E;rest=E-W0
    lowE=[];highE=[]
    for e in rest:
        x,y=e
        # an edge is high if it has a vertex above the window, or joins two window vertices that are open above
        if max(abs(x[0]),abs(y[0]))>hi:highE.append(e)
        elif min(abs(x[0]),abs(y[0]))<lo:lowE.append(e)
        else:
            v,t=x
            if v>0:
                pat=P[0] if (not sd or t==1) else P[1];op=any(v-2*s<lo for s in pat[((v-h)//2)%p])
            else:
                pat=P[0] if (not sd or t==0) else P[1];op=any((-v-h)//2%p==(r-s)%p and -v+2*s>hi for r in range(p) for s in pat[r]);op=not op
            (lowE if op else highE).append(e)
    for j in range(1,J+1):
        d=2*j*p;sg=lambda x:(x[0]+d if x[0]>0 else x[0]-d,x[1])
        N=set(lowE)|{frozenset(map(sg,e)) for e in highE}|strand(hi+d)
        A,B=2*(a+j*p)+h,2*(a+m+j*p)+h
        G={(v,0) for v in range(-A,B+1,2)}
        if sd:G|={(v,1) for v in range(-A+2*al,B+2*be+1,2)}
        if co:G-={(0,0),(0,1)}
        adj={x:[] for x in G}
        for e in N:
            x,y=e;assert x[0]+y[0] in cub and (not sd or x[1]!=y[1]);adj[x].append(y);adj[y].append(x)
        ends=[x for x in G if len(adj[x])==1];assert len(ends)==2 and all(len(z) in(1,2) for z in adj.values())
        q=[None,ends[0]]
        while True:
            nx=[z for z in adj[q[-1]] if z!=q[-2]]
            if not nx:break
            q.append(nx[0])
        assert len(q)-1==len(G)
        if mem>=0:assert set(ends)=={path[0],path[-1]}
L=open(Z+'strip.txt').read().split('\n')[:-1];F=open(Z+'strip_free.txt').read().split('\n')[:-1]
i=int(sys.argv[1]);S=(L+F)[i::2]
for l in S:test(l,3)
print('pumped paths built and checked:',3*len(S),'from',len(S),flush=True)
