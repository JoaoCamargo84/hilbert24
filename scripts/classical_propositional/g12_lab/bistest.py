import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
def direct(s,ms,bound):
    t=s; e=F.hub(s)
    for m in ms:
        if F.size(t,m)>bound: return None
        t=F.step(t,m); e=F.hub(F.step(e,m))
    return len(F.alive(t)),e.n
def leaves(t): return [t] if isinstance(t,int) else leaves(t[1])+leaves(t[2])
rng=random.Random(5); st=Counter(); t0=time.time()
while time.time()-t0<60:
    A=gen2.formula(rng,rng.randrange(2,5))
    nl=gen2.count(A) if hasattr(gen2,'count') else str(A).count(',')+1 if not isinstance(A,int) else 1
    ls=[l for l in leaves(A)]; L={l:rng.choice((1,-1,2,-2)) for l in ls}
    try: smp=gen2.sample(rng,A,L,rng.choice((.5,.8)),rng.choice((.5,.8)))
    except Exception as ex: st[type(ex).__name__+str(ex)[:60]]+=1; continue
    if not smp: st['none']+=1; continue
    s=smp[0] if isinstance(smp,tuple) and hasattr(smp[0],'loc') else smp
    if not hasattr(s,'seq') or not hasattr(s,'cuts'):
        st['shape '+str(type(smp))]+=1; continue
    ms=[]; u=s
    r=s
    while r.cuts:
        m=rng.choice(F.moves(r)); ms.append(m)
        if F.size(r,m)>3000: ms=None; break
        r=F.step(r,m)
    if ms is None: st['big']+=1; continue
    d=direct(s,ms,3000)
    b=bis.run(s,ms)
    if b is None: st['bis big']+=1; continue
    st[('direct tight',d[0]==d[1],'quotient tight',b[0])]+=1
    st['max classes']=max(st['max classes'],0)
for q,v in st.items(): print(q,v)
