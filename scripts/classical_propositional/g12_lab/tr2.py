import sys,random,itertools,io,contextlib
import gen as G, fast as F, bis
from strict2 import CASES,realize2
from tracer import trace
name,seed,k=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); lits=sys.argv[4].split(',')
A,L,XF,ox,YF,oy=CASES[name]; rng=random.Random(seed)
X=realize2(rng,A,1,XF,L,set(ox),k); Y=realize2(rng,A,-1,YF,L,set(oy),k); s=G.encode(X[0],X[1],Y[0],Y[1])
print('links',X[0].n,Y[0].n)
comp=['','1','11','110','111','1100']
best=[]
for o in itertools.permutations(comp):
    if any(p and o.index(p[:-1])>o.index(p) for p in comp): continue
    for pos in range(3):
        L2=list(lits); L2.insert({0:0,1:3,2:len(L2)}[pos],'10')
        b=io.StringIO()
        with contextlib.redirect_stdout(b): r=trace(s,list(o)+L2,{},6)
        best.append((len(L2) if r is None else L2.index(r),o,L2,b.getvalue()))
best.sort(key=lambda q:-q[0])
for b in best[:1]: print(b[0],b[1],b[2]); print(b[3][:3000])
print([ (b[0],b[1][2:],b[2].index('10')) for b in best])
