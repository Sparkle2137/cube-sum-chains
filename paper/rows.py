# Writes data.json (the rows printed in Appendix B) from ../data.
import json,os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
D='../data/'
fam={}
for l in open(D+'family.txt'):
    if l[0]!='#':
        i,ty,a,b=l.split(); fam[int(i)]=(ty,int(a),int(b))
def num(v): return str(v//2) if v%2==0 else str(v)+'/2'
def el(v,s): return num(v)+('' if s=='P' else s)
opp={'L':'R','R':'L','P':'P'}
rows=[]
for l in open(D+'tables.txt'):
    if l[0]=='#': continue
    p=[x.split() for x in l.split('|')]; f,t=int(p[0][0]),int(p[0][1]); out=[];prev=None
    for x in p[1:]:
        if x[0]=='s': a=b=(int(x[1]),x[2]); lab=None
        else:
            g,dl,q,s,dr=int(x[0]),int(x[1]),int(x[2]),x[3],x[4]; ty,ea,eb=fam[g]; h=ty in 'HBU'
            a=(8*(2*ea+h)+q,s); b=(8*(2*eb+h)-q,opp[s]) if ty in 'CDB' else (8*(2*eb+h)+q,s)
            if dr=='-': a,b=b,a
            lab='%d%s%s'%(g,{-1:'−',0:'',1:'+'}[dl],'' if dr=='+' else 'ʳ')
        if prev: 
            c=round(((prev[0]+a[0])/2)**(1/3)); assert 2*c**3==prev[0]+a[0]; out.append(str(c))
        out.append([el(*a),el(*b),lab]); prev=b
    rows.append([f,fam[f][0],t,out])
def e(ty,v): return num(2*v+(1 if ty in 'HBU' else 0))
famr=[[i,ty,e(ty,a)+('' if ty in 'AH' else 'L'),e(ty,b)+('' if ty in 'AH' else ('R' if ty in 'CDB' else 'L'))] for i,(ty,a,b) in fam.items()]
json.dump({'rows':rows,'fam':famr},open('data.json','w'),ensure_ascii=False)
for r in rows:
    if r[1]=='A': print(r)
