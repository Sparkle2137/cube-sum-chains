# second check of none.txt, unrelated to the two search programs (needs: pip install ortools).   usage: python3 none_cpsat.py [part parts]
# Pairs in which a number has no possible neighbour, or three numbers have at most one, are settled by counting; the others go to the CP-SAT solver.
import os,sys,time
from ortools.sat.python import cp_model
def row(c,n,t=40):
    m=cp_model.CpModel();arcs=[];lit={}
    for x in range(1,n+1):
        for p in((0,x),(x,0)):
            lit[p]=m.NewBoolVar('');arcs.append((*p,lit[p]))
    k=0
    while k**3+c<2*n:
        s=k**3+c
        for x in range(max(1,s-n),min(n,s-1)+1):
            y=s-x
            if x!=y: lit[x,y]=m.NewBoolVar('');arcs.append((x,y,lit[x,y]))
        k+=1
    m.AddCircuit(arcs);s=cp_model.CpSolver();s.parameters.max_time_in_seconds=t;s.parameters.num_workers=1
    r=s.Solve(m)
    if r in(cp_model.OPTIMAL,cp_model.FEASIBLE):
        nx={a:b for(a,b),v in lit.items() if s.Value(v)};p=[];x=nx[0]
        while x: p.append(x);x=nx[x]
        S={j**3+c for j in range(60)}
        assert sorted(p)==list(range(1,n+1)) and all(a+b in S for a,b in zip(p,p[1:]))
        return 'ROW'
    return 'NONE' if r==cp_model.INFEASIBLE else '?'
def counted(c,n):
    S=[k**3+c for k in range(12)];d=[sum(1 for t in S if 1<=t-x<=n and t!=2*x) for x in range(1,n+1)]
    return 0 in d or d.count(1)>2
if __name__=='__main__':
    P=[tuple(map(int,l.split())) for l in open(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/none.txt')]
    H=[p for p in P if not counted(*p)];print('pairs',len(P),'settled by counting',len(P)-len(H),'for the solver',len(H),flush=True)
    a,b=(int(sys.argv[1]),int(sys.argv[2])) if len(sys.argv)>2 else (0,1);r={}
    for c,n in H[a::b]:
        x=row(c,n,900);r[x]=r.get(x,0)+1
        if x!='NONE':print(x,c,n,flush=True)
    print(r)
