# sets of ranges.txt that are not complete in the reports; only shards given that have finished.  usage: todo.py shards nshards out reports...
import sys,collections
fin=set(map(int,sys.argv[1].split(','))); ns=int(sys.argv[2])
M=collections.defaultdict(list)
for l in open('members.txt'):
    w=l.split(); M[' '.join(w[:6])].append(' '.join(w[6:]))
full=collections.defaultdict(set)
for f in sys.argv[4:]:
    for l in open(f):
        w=l.split(); full[' '.join(w[:6])]|=set(range(int(w[6]),int(w[7])+1))
j=0;n=0;s=0
with open(sys.argv[3],'w') as o:
    for l in open('ranges.txt'):
        w=l.split(); k=' '.join(w[:6]); lo,hi=int(w[6]),int(w[7])
        for x in range(lo,hi+1,1000):
            if j%ns in fin:
                for b in range(x,min(hi,x+999)+1):
                    if b not in full[k]:
                        s+=1
                        for e in M[' '.join(w[:5]+[str(min(int(w[5]),44))])]: print(k,b,e,file=o); n+=1
            j+=1
print('sets',s,'paths',n)
