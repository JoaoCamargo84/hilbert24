"""strict search for inputs built from families, several derivations with random preference orders joined."""
import sys,random,time
import gen as G, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from realize import derive,joinat,contract,D,T
from strict import search
f=lambda *a:[frozenset(x) for x in a]
def realize2(rng,A,s,fam,L,ones,k):
    """k random derivations and one for every piece, joined at common pieces with a context"""
    ds=[]; done=set()
    for p in fam:
        for _ in range(200):
            rest=[q for q in fam if q!=p]; rng.shuffle(rest); d=derive(A,s,[p]+rest,L,ones)
            if any(q==p for q,_ in d.inst): break
        else: return None
        ds.append(d)
    for _ in range(k):
        r=list(fam); rng.shuffle(r); ds.append(derive(A,s,r,L,ones))
    acc=ds.pop(0); done|={q for q,_ in acc.inst}
    left=ds
    while left:
        for d in left:
            best=next(((i,j) for i,(q,c) in enumerate(acc.inst) for j,(q2,c2) in enumerate(d.inst) if q==q2 and c is not None and c2 is not None),None)
            if best: break
        else: return None
        left.remove(d); done|={q for q,_ in d.inst}
        i,j=best; x,r=T(acc.x,acc.inst[i][1],d.x,d.inst[j][1]); acc.inst[i][1]=r
        acc=D(x,joinat(acc.at,d.at),acc.inst+[z for m,z in enumerate(d.inst) if m!=j]); contract(acc)
    return (acc.x,acc.at[A][0],done) if A in acc.at else None
S=9
CASES={}
A1=('|',5,('&',S,('|',('&',('&',0,1),2),('&',3,4)))); L1={5:1,0:-1,1:2,3:-2,2:3,4:-3,S:4}
CASES['s&core']=(A1,L1,f((0,5),(0,),(1,3),(2,4),(3,),(4,),(S,)),f((0,5),(1,3),(2,4)),f((5,),(S,),(0,1,2),(1,2),(2,),(3,4),(4,)),[])
CASES['s&core, 1']=(A1,L1,f((0,5),(0,),(1,3),(1,),(2,4),(3,),(4,),(S,)),f((0,5),(1,3),(2,4)),f((5,),(S,),(0,1,2),(1,2),(2,),(3,4),(4,)),[])
def job(a):
    name,seed,secs,cap,k=a; A,L,XF,ox,YF,oy=CASES[name]; rng=random.Random(seed)
    X=realize2(rng,A,1,XF,L,set(ox),k); Y=realize2(rng,A,-1,YF,L,set(oy),k)
    if X is None or Y is None: return name,Counter(['no input']),None
    s=G.encode(X[0],X[1],Y[0],Y[1]); st=Counter(); st['links %d+%d'%(X[0].n,Y[0].n)]+=1; st['closed %s'%(len(F.alive(s))==s.n)]+=1
    return name,st,search(s,rng,secs,cap,st)
if __name__=='__main__':
    secs,cap,k=map(int,sys.argv[1:4])
    with ProcessPoolExecutor(8) as ex: res=list(ex.map(job,[(n,q,secs,cap,k) for q in range(4) for n in CASES]))
    for r in res:
        print(r[0],dict(sorted(r[1].items())))
        if r[2]: print('     ',r[2][0]); print('      tight',r[2][1][:2])
