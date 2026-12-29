import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from keep2 import at
def pumped(s,e):
    E={i for i in range(s.n) if e[i]}
    Et=0
    for i in E: Et|=(1<<(2*i))|(1<<(2*i+1))
    far=[i for i in range(s.n) if i not in E and not ((s.adj[2*i]|s.adj[2*i+1])&Et)]
    if not far: return False
    sub=F.keep(s,far); return bool(F.alive(sub))
def job(a):
    part,secs=a; rng=random.Random(5000+part); st=Counter(); t0=time.time()
    while time.time()-t0<secs:
        n=rng.randrange(2,6); A=gen2.formula(rng,n)
        L={l:rng.choice((1,-1,2,-2,3)) if rng.random()<.6 else 10+l for l in range(n)}
        s0=gen2.sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
        if s0 is None or s0.n>40: continue
        for _ in range(3):
            s=s0; e=bis.early(s,[True]*s.n); good=True; k=0; first=None; ok=True
            while s.cuts:
                m=rng.choice(F.moves(s))
                if F.size(s,m)>2500: ok=False; break
                if m[1] is not None:
                    T=range(s.n); tT=(at(s,T,m[0],0),at(s,T,m[0],1))
                    if tT[0]!=tT[1]: good=False
                s,e=bis.lstep(s,e,m); e=bis.early(s,e); s,e=bis.quotient(s,e); k+=1
                if first is None and pumped(s,e): first=(k,'C' if m[1] is None else 'L')
            if not ok: continue
            tight=set(F.alive(s))=={i for i in range(s.n) if e[i]}
            st['both-or-none' if good else 'other', 'tight' if tight else 'not tight', 'pumped at some step' if first else 'never pumped']+=1
    return st
if __name__=='__main__':
    T=Counter()
    with ProcessPoolExecutor(8) as ex:
        for s in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s
    for q,v in sorted(T.items(),key=repr): print(v,q)
