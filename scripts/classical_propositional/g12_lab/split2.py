import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from keep2 import at
def freehub(s,ls):
    sub=F.keep(s,ls); return {ls[k] for k in F.alive(sub,cutsfree=tuple(s.cuts))}
def job(a):
    part,secs=a; rng=random.Random(4000+part); st=Counter(); t0=time.time()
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
                if m[1] is not None and at(s,range(s.n),m[0],0) and at(s,range(s.n),m[0],1):
                    z,q=m; E={i for i in range(s.n) if e[i]}; P=set(F.alive(s,cutsfree=tuple(s.cuts)))
                    if P>E:
                        Hs={i for i in range(s.n) if any(s.loc[t][0]==z and s.loc[t][1][0]==q for t in (2*i,2*i+1))}
                        Gs={i for i in range(s.n) if any(s.loc[t][0]==z and s.loc[t][1][0]==1-q for t in (2*i,2*i+1))}
                        Bs=[i for i in range(s.n) if i not in Hs and i not in Gs]
                        a1=freehub(s,sorted(set(Bs)|Hs)); a2=freehub(s,sorted(set(Bs)|Gs)); a0=freehub(s,Bs)
                        late_h=bool(Hs-E)
                        st['free hub of T inside the union' if P<=(a1|a2) else 'NOT INSIDE']+=1
                        k=('B+H or B+G has a late-only free link' if (a1|a2)-E else 'NO')
                        st[k]+=1
                        if k=='NO': st['  NO: late-only host',late_h,'free hub of B nonempty',bool(a0)]+=1
                t,f=bis.lstep(s,e,m); f=bis.early(t,f); s,e=bis.quotient(t,f)
    return st
if __name__=='__main__':
    T=Counter()
    with ProcessPoolExecutor(8) as ex:
        for s in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s
    for q,v in sorted(T.items(),key=repr): print(v,q)
