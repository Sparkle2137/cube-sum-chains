import collections,glob
import os;Z=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/'
kinds=collections.defaultdict(set)
for l in open(Z+'members.txt'):
    w=list(map(int,l.split()));kinds[w[5]].add(tuple(w[:5]))
dom={}
for l in open(Z+'domain.txt'):
    w=list(map(int,l.split()));dom[tuple(w[:5]),w[5]]=[(x,10**9 if y<0 else y) for x,y in zip(w[6::2],w[7::2])]
print('domain intervals with b<max(a,0):',sum(1 for (k,a),r in dom.items() for x,y in r if x<max(a,0)),'largest open start',max(r[-1][0] for r in dom.values()),'all last open',all(r[-1][1]==10**9 for r in dom.values()))
mu=lambda k,a,b:b-a+(min(k[2],k[3]) if k[1] else 0)
def ind(k,a,b):
    if a>=131:return k in kinds[44] and mu(k,a,b)>=6
    return any(x<=b<=y for x,y in dom.get((k,a),()))
ch=collections.defaultdict(list)
for l in open(Z+'children.txt'):
    w=list(map(int,l.split()));ch[tuple(w[:5]),w[5],w[6]].append((tuple(w[7:12]),w[12],w[13]))
base=collections.defaultdict(set)
for f in glob.glob(Z+'rep/r[0-9]*.txt')+glob.glob(Z+'rep/rep_*.txt'):
    for l in open(f):
        w=list(map(int,l.split()));base[tuple(w[:5]),w[5]].update(range(w[6],w[7]+1))
S=dict(tuple(map(int,l.split())) for l in open(Z+'strip_start.txt'))
bad=0;tot=0;onlybase=0
for a in range(-1,1061):
    for k in kinds[min(a,44)]:
        B=base.get((k,a),())
        rr=[]
        for t in range(8):
            if a<356:rr.append(ch[k,a,t])
            else:rr.append([(q,x+(a-1000)//8,d) for q,x,d in ch[k,1000+a%8,t]])
            assert rr[-1]
        for b in range(0,5400):
            if not ind(k,a,b):continue
            tot+=1
            if b in B:onlybase+=1;continue
            m=mu(k,a,b)
            if 6<=m<=47 and a>=S[m]:continue
            if all(ind(q,x,b//8+d) for q,x,d in rr[b%8]):continue
            bad+=1
print('triples',tot,'by base',onlybase,'uncovered',bad)
