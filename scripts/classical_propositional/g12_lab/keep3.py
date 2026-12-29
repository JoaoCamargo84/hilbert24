"""L1, L2, L3 on larger inputs from gen2.sample (random formulas with 3 to 6 leaves)."""
import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from keep import strict
from keep2 import at
def job(a):
    part,secs=a; rng=random.Random(1000+part); st=Counter(); t0=time.time(); ex=[]
    while time.time()-t0<secs:
        n=rng.randrange(3,7); A=gen2.formula(rng,n)
        L={l:rng.choice((1,-1,2,-2,3)) if rng.random()<.6 else 10+l for l in range(n)}
        s0=gen2.sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
        if s0 is None or s0.n>40: continue
        st['inputs']+=1
        for _ in range(3):
            s=s0; e=bis.early(s,[True]*s.n); prev=strict(s,e); first=True
            while s.cuts:
                m=rng.choice(F.moves(s))
                if F.size(s,m)>2500: st['big']+=1; break
                if m[1] is not None:
                    T=range(s.n); tT=(at(s,T,m[0],0),at(s,T,m[0],1))
                    lab='both' if all(tT) else 'none' if not any(tT) else 'one'
                else: lab='C'
                s2,e2=bis.lstep(s,e,m); e2=bis.early(s2,e2); s2,e2=bis.quotient(s2,e2)
                now=strict(s2,e2) if s2.cuts else set(F.alive(s2))>{i for i in range(s2.n) if e2[i]}
                if lab in ('C','both','none') and prev: st[lab,'kept' if now else 'LOST']+=1
                if lab=='both' and first: st['L3 first both', 'created' if now else 'NOT']+=1
                if lab in ('both','one'): first=False
                if (lab in ('C','both','none') and prev and not now) and len(ex)<3: ex.append((A,L,lab))
                s,e,prev=s2,e2,now
    return st,ex
if __name__=='__main__':
    T=Counter(); E=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s; E+=e
    for q,v in sorted(T.items(),key=repr): print(v,q)
    for e in E: print(e)
