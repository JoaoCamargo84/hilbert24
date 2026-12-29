import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from keep2 import at
def job(a):
    part,secs=a; rng=random.Random(6000+part); st=Counter(); t0=time.time()
    while time.time()-t0<secs:
        n=rng.randrange(2,6); A=gen2.formula(rng,n)
        L={l:rng.choice((1,-1,2,-2,3)) if rng.random()<.6 else 10+l for l in range(n)}
        s0=gen2.sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
        if s0 is None or s0.n>40: continue
        for _ in range(3):
            s=s0; e=bis.early(s,[True]*s.n)
            while s.cuts:
                m=rng.choice(F.moves(s))
                if F.size(s,m)>2500: break
                E={i for i in range(s.n) if e[i]}; P=set(F.alive(s,cutsfree=tuple(s.cuts)))
                both=m[1] is not None and at(s,range(s.n),m[0],0) and at(s,range(s.n),m[0],1)
                s2,e2=bis.lstep(s,e,m); e2=bis.early(s2,e2); s2,e2=bis.quotient(s2,e2)
                if (both or m[1] is None) and P>E:
                    E2={i for i in range(s2.n) if e2[i]}; P2=set(F.alive(s2,cutsfree=tuple(s2.cuts))) if s2.cuts else set(F.alive(s2))
                    st['L2' if both else 'L1', 'classes before %d'%min(len(P-E),3), 'after %d'%min(len(P2-E2),3)]+=1
                s,e=s2,e2
    return st
if __name__=='__main__':
    T=Counter()
    with ProcessPoolExecutor(8) as ex:
        for s in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s
    for q,v in sorted(T.items(),key=repr): print(v,q)
