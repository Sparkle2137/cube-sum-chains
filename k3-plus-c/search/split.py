import sys
S=[];R={}
for l in open(sys.argv[1]):
    w=l.split()
    if int(w[6])<=1200: S.append(l)
    else: R[' '.join(w[:6])+' '+w[6]]=1
open(sys.argv[2],'w').writelines(S)
with open(sys.argv[3],'w') as o:
    for k in R: *q,b=k.split(); print(*q,int(b)-3,b,file=o)
print(len(S),len(R))
