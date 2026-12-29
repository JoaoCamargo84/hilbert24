import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from keep2 import at
def kinds(s,e):
    E={i for i in range(s.n) if e[i]}; Hb=set(F.alive(s)); P=set(F.alive(s,cutsfree=tuple(s.cuts)))
    return ('i' if Hb>E else '')+('ii' if P>Hb else '')
def job(a):
    part,secs=a; rng=random.Random(2000+part); st=Counter(); t0=time.time()
    while time.time()-t0<secs:
        n=rng.randrange(2,6); A=gen2.formula(rng,n)
        L={l:rng.choice((1,-1,2,-2,3)) if rng.random()<.6 else 10+l for l in range(n)}
        s0=gen2.sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
        if s0 is None or s0.n>40: continue
        for _ in range(3):
            s=s0; e=bis.early(s,[True]*s.n); seen=False; good=True
            while s.cuts:
                m=rng.choice(F.moves(s))
                if F.size(s,m)>2500: good=False; break
                if m[1] is not None:
                    T=range(s.n); tT=(at(s,T,m[0],0),at(s,T,m[0],1))
                    if tT[0]!=tT[1]: good=False
                s,e=bis.lstep(s,e,m); e=bis.early(s,e); s,e=bis.quotient(s,e)
                if m[1] is not None and all(tT): seen=True
                if seen and good: st['before end' if s.cuts else 'end', kinds(s,e) or 'NONE']+=1
    return st
if __name__=='__main__':
    T=Counter()
    with ProcessPoolExecutor(8) as ex:
        for s in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s
    for q,v in sorted(T.items(),key=repr): print(v,q)
