import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from keep2 import at
def desc(s,i,z,q,E,P):
    out=[]
    for t in (2*i,2*i+1):
        r,p=s.loc[t]
        if r==z: out.append('at l, '+('host side' if p[0]==q else 'guest side'))
        elif r in s.cuts:
            # are there free-alive tokens of the other side at this cut in the same block? approximate: any adjacent other-side token in P
            nb=[j for j in range(2*s.n) if s.adj[t]>>j&1 and j//2 in P and s.loc[j][0]==r and s.loc[j][1][0]!=p[0]]
            out.append('other cut, partners '+('yes' if nb else 'NONE'))
        else: out.append('context')
    return tuple(sorted(out))
def job(a):
    part,secs=a; rng=random.Random(7000+part); st=Counter(); t0=time.time()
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
                if both and len(P-E)==1:
                    w,=P-E; st[desc(s,w,m[0],m[1],E,P)]+=1
                s,e=bis.lstep(s,e,m); e=bis.early(s,e); s,e=bis.quotient(s,e)
    return st
if __name__=='__main__':
    T=Counter()
    with ProcessPoolExecutor(8) as ex:
        for s in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s
    for q,v in sorted(T.items(),key=lambda z:-z[1]): print(v,q)
