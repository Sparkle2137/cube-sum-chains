# search side: domain.txt = ranges of b per (kind,a) for a<=130, last range open (-1), from the existence map
import collections,sys
ex=collections.defaultdict(set)
for l in open('../exist.txt'):
    *k,a,b=map(int,l.split()); ex[tuple(k),a].add(b)
have=set()
for l in open('members.txt'):
    w=list(map(int,l.split())); have.add((tuple(w[:5]),w[5]))
o=open('domain.txt','w'); n=0
for a in range(-1,131):
    for k in sorted({k for k,x in have if x==min(a,44)}):
        s=sorted(b for b in ex[k,a] if b<=660); assert 660 in s,(k,a)
        r=[];
        for b in s:
            if r and r[-1][1]==b-1: r[-1][1]=b
            else: r.append([b,b])
        r[-1][1]=-1
        print(*k,a,*[x for y in r for x in y],file=o); n+=1
print(n)
