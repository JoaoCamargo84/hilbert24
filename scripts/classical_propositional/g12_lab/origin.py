import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from keep2 import at
def origins(s,z,q):
    f1=F.side(s,z,q); f2=F.side(s,z,1-q); hosts=[i for i in f1 if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]; hs=set(hosts)
    gs={i for i in f2 if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z}
    out=[('base',None,i) for i in f1 if i not in hs]
    for h in hosts:
        for g in f2: out.append(('fused' if g in gs else 'world',h,g))
    return out
def cls(i,P,E): return 'E' if i in E else 'W' if i in P else 'dead'
def job(a):
    part,secs=a; rng=random.Random(3000+part); st=Counter(); t0=time.time()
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
                lit=m[1] is not None and at(s,range(s.n),m[0],0) and at(s,range(s.n),m[0],1)
                t,f=bis.lstep(s,e,m); f=bis.early(t,f)
                if lit and P>E:
                    og=origins(s,*m); assert len(og)==t.n
                    E2={i for i in range(t.n) if f[i]}; P2=set(F.alive(t,cutsfree=tuple(t.cuts))) if t.cuts else set(F.alive(t))
                    # creation inside the early part?
                    eonly=[i for i in range(t.n) if all(x is None or x in E for x in og[i][1:])]
                    sub=F.keep(t,eonly); Pe={eonly[k] for k in (F.alive(sub,cutsfree=tuple(t.cuts)) if t.cuts else F.alive(sub))}
                    created=Pe>E2
                    W=P2-E2
                    kinds=Counter()
                    for i in W:
                        k,hh,o=og[i]
                        kinds[(k,'host '+cls(hh,P,E) if hh is not None else '', 'link '+cls(o,P,E))]+=1
                    key='created in early part' if created else 'from late-only links'
                    st[key]+=1
                    if not created:
                        for kk in kinds: st['  witness',kk]+=1
                s,e=bis.quotient(t,f)
    return st
if __name__=='__main__':
    T=Counter()
    with ProcessPoolExecutor(8) as ex:
        for s in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s
    for q,v in sorted(T.items(),key=repr): print(v,q)
