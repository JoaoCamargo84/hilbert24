import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from bistest0 import direct,leaves
def show(s):
    out=[]
    for i in range(s.n): out.append(str(s.loc[2*i])+'-'+str(s.loc[2*i+1]))
    return out
rng=random.Random(5); st=Counter(); t0=time.time(); best={}
while time.time()-t0<60:
    A=gen2.formula(rng,rng.randrange(2,4)); ls=leaves(A); L={l:rng.choice((1,-1,2,-2)) for l in ls}
    s=gen2.sample(rng,A,L,rng.choice((.5,.8)),rng.choice((.5,.8)))
    if not s: continue
    ms=[]; r=s
    while r.cuts:
        m=rng.choice(F.moves(r)); ms.append(m)
        if F.size(r,m)>3000: ms=None; break
        r=F.step(r,m)
    if ms is None: continue
    d=direct(s,ms,3000)
    z=s.cuts[0]
    tx={p[1:] for q,p in s.loc if q==z and p[0]==0}; ty={p[1:] for q,p in s.loc if q==z and p[0]==1}
    k=(len(ls),'both touched' if len(tx&ty) else '-',len(tx),len(ty),len(tx&ty))
    st[k,d[0]==d[1]]+=1
    if d[0]==d[1]:
        key=k
        if key not in best or best[key][0]>s.n: best[key]=(s.n,A,L,ms,d,s.seq,show(s))
for q,v in sorted(st.items(),key=repr): print(q,v)
for q,v in sorted(best.items(),key=repr)[:6]: print(q); print('    ',*v,sep='\n     ')
