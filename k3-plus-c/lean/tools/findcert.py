#!/usr/bin/env python3
"""usage: findcert.py pairs.txt certificates.json      finds a certificate for each pair c n (needs numpy and scipy)
A certificate is a tree: ["B", u, v, A, B]: the case that u, v are neighbours, and the case that they are not; ["L", weights y(1..n), bound for the ends, sets
with weights, denominator]. The weights are a dual solution of the linear program "two neighbours for each number, at most |S| - 1 pairs in S", scaled to
integers and checked here with integers. The checker in Lean (SearchDef.lean) checks them again; this program is not part of the proof."""
import sys, json, numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from multiprocessing import Pool
def edges(c,n):
    E=[];k=0
    while k**3+c<2*n:
        s=k**3+c
        for x in range(max(1,s-n),(s+1)//2):
            if x!=s-x and 1<=s-x<=n: E.append((x,s-x))
        k+=1
    return E
def comps(n,E,x):
    p=list(range(n+1))
    def f(a):
        while p[a]!=a: p[a]=p[p[a]]; a=p[a]
        return a
    for (u,v),w in zip(E,x):
        if w>1e-6: p[f(u)]=f(v)
    d={}
    for i in range(n+1): d.setdefault(f(i),[]).append(i)
    return list(d.values())
def sw(n,E,x):
    """global min cut (Stoer-Wagner) of the support; returns value, side without 0"""
    W=np.zeros((n+1,n+1))
    for (u,v),w in zip(E,x): W[u,v]+=w; W[v,u]+=w
    G=[[i] for i in range(n+1)]; act=np.ones(n+1,bool); best=(9,None); out=[]
    for ph in range(n,0,-1):
        w=W[0].copy(); inA=~act; inA=inA.copy(); inA[0]=True; prev=0; last=0
        for _ in range(ph):
            ww=np.where(inA,-1,w); t=int(ww.argmax()); inA[t]=True; prev,last=last,t; cut=w[t]; w=w+W[t]
        if cut<2-1e-5: out.append((cut,set(G[last])))
        # merge last into prev
        G[prev]=G[prev]+G[last]; W[prev]+=W[last]; W[:,prev]+=W[:,last]; W[prev,prev]=0; act[last]=False
        W[last]=0; W[:,last]=0
    return out
class P:
    def __init__(s,c,n):
        s.c,s.n=c,n; s.E=[(0,i) for i in range(1,n+1)]+edges(c,n); s.m=len(s.E)
        r=[v for e in s.E for v in e]; co=[i for i in range(s.m) for _ in range(2)]
        s.A=sp.csr_matrix((np.ones(2*s.m),(r,co)),shape=(n+1,s.m)); s.cuts=[]; s.rows=[]
    def add(s,S):
        if S in s.cuts: return
        s.cuts.append(S); s.rows.append(np.array([1.0*((u in S)and(v in S)) for u,v in s.E]))
    def solve(s,lo,hi,obj=None):
        Au=sp.csr_matrix(np.array(s.rows)) if s.cuts else None
        return linprog(np.zeros(s.m) if obj is None else obj,A_ub=Au,b_ub=[len(S)-1 for S in s.cuts] or None,A_eq=s.A,b_eq=2*np.ones(s.n+1),bounds=np.c_[lo,hi],method='highs')
    def lpx(s,lo,hi):
        while 1:
            r=s.solve(lo,hi)
            if r.status!=0: return None
            C=[set(S) for S in comps(s.n,s.E,r.x) if 0 not in S]
            k=len(s.cuts)
            if C:
                for S in C: s.add(S)
            else:
                for v,S in sw(s.n,s.E,r.x): s.add(S if 0 not in S else set(range(s.n+1))-S)
            if len(s.cuts)==k: return r.x
def exact(c,n,E,y,cuts,I,X,th):
    """integer data; returns lhs - rhs (> 0: no row)"""
    w=lambda u,v:y[u]+y[v]-sum(z for z,S in cuts if u in S and v in S)
    L=sum(2*y[v]-max(0,y[v]-th)-sum(z for z,S in cuts if v in S) for v in range(1,n+1))-2*th+sum(z for z,S in cuts)
    L+=sum(max(0,-w(*e)) for e in I)+sum(max(0,w(*e)) for e in X)
    return L-sum(max(0,w(u,v)) for u,v in E if u>0)
def farkas(p,I,X,cuts,eps=0.02):
    n=p.n; m=p.m; k=len(cuts); E=p.E
    # variables y (n+1), t (m), z (k);   maximise 2 sum y - sum t - sum z(|S|-1)
    cost=np.r_[-2*np.ones(n+1),np.ones(m),np.array([len(S)-1+eps for S in cuts])] if k else np.r_[-2*np.ones(n+1),np.ones(m)]
    r=[];co=[];va=[]
    for i,(u,v) in enumerate(E):
        r+=[i,i,i];co+=[u,v,n+1+i];va+=[1,1,-1]
        for j,S in enumerate(cuts):
            if u in S and v in S: r.append(i);co.append(n+1+m+j);va.append(-1)
    A=sp.csr_matrix((va,(r,co)),shape=(m,n+1+m+k))
    b=[(-1,1)]*(n+1)
    for i,e in enumerate(E): b.append((None,None) if e in I else (0,None))
    b+=[(0,None)]*k
    keep=[i for i,e in enumerate(E) if e not in X]
    s=linprog(cost,A_ub=A[keep],b_ub=np.zeros(len(keep)),bounds=b,method='highs-ds')
    return s.x[:n+1],s.x[n+1+m:],s.fun
def leaf(p,I,X):
    cuts=list(p.cuts)
    y,z,f=farkas(p,I,X,cuts)
    if f>-1e-7: y,z,f=farkas(p,I,X,cuts,0)
    if f>-1e-7: raise Exception('no certificate')
    cuts=[S for S,t in zip(cuts,z) if t>1e-7]
    # drop cuts one by one while it stays infeasible
    i=0
    while i<len(cuts) and len(cuts)<40:
        C=cuts[:i]+cuts[i+1:]
        if farkas(p,I,X,C)[2]<-1e-4: cuts=C
        else: i+=1
    y,z,f=farkas(p,I,X,cuts)
    if f>-1e-7: y,z,f=farkas(p,I,X,cuts,0)
    for D in range(1,128):
        Y=[round(t*D) for t in y]; Z=[round(t*D) for t in z]; C=[(q,S) for q,S in zip(Z,cuts) if q>0]
        g=exact(p.c,p.n,p.E,Y,C,I,X,-Y[0])
        if g>0: return Y,C,-Y[0],g,D
    raise Exception('rounding')
def run(cn):
    p=P(*cn); st=[]; 
    def rec(lo,hi,I,X):
        x=p.lpx(lo,hi)
        if x is None:
            Y,C,th,g,D=leaf(p,I,X); return ['L',Y[1:],th,[[z,sorted(S)] for z,S in C],D]
        f=np.where((x>1e-6)&(x<1-1e-6)&(np.arange(p.m)>=p.n))[0]; assert len(f)
        best=None
        for e in sorted(f,key=lambda e:abs(x[e]-.5))[:12]:
            h2=hi.copy(); h2[e]=0; l2=lo.copy(); l2[e]=1
            a=p.lpx(lo,h2) is None; b=p.lpx(l2,hi) is None
            if a and b: best=(3,e); break
            if best is None or a+b>best[0]: best=(a+b,e)
        e=int(best[1]); h2=hi.copy(); h2[e]=0; l2=lo.copy(); l2[e]=1; E=p.E[e]
        return ['B',E[0],E[1],rec(l2,hi,I+[E],X),rec(lo,h2,I,X+[E])]
    try: return cn,rec(np.zeros(p.m),np.ones(p.m),[],[])
    except Exception as ex: return cn,'ERR '+repr(ex)
if __name__=='__main__':
    L=[tuple(map(int,l.split()[:2])) for l in open(sys.argv[1])]
    with Pool(4) as q, open(sys.argv[2],'w') as o:
        for cn,t in q.imap(run,L,4):
            if isinstance(t,str): print(cn,t,flush=True)
            else: print(json.dumps([*cn,t]),file=o,flush=True)
