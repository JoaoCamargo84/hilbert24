import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from keep2 import at
from split import freehub
def job(a):
    part,secs=a; rng=random.Random(8000+part); st=Counter(); t0=time.time(); worst=(2,None)
    while time.time()-t0<secs:
        n=rng.randrange(3,7); A=gen2.formula(rng,n)
        L={l:rng.choice((1,-1,2,-2,3)) if rng.random()<.6 else 10+l for l in range(n)}
        s0=gen2.sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
        if s0 is None or s0.n>40: continue
        from collections import Counter as _C
        twice=any(v>1 for v in _C(s0.loc).values())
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
                        a=freehub(s,sorted(set(Bs)|Hs))|freehub(s,sorted(set(Bs)|Gs))
                        D=P-E; good=D&a
                        st['steps']+=1
                        st['steps, a leaf with two tokens' if twice else 'steps, every leaf at most once']+=1
                        if len(good)<len(D): st['some witness on a cycle'+(', a leaf with two tokens' if twice else ', every leaf at most once')]+=1
                        fr=len(good)/len(D)
                        if fr<worst[0]: worst=(fr,(len(good),len(D),len(s.cuts)))
                        if not good: st['COUNTEREXAMPLE']+=1
                s,e=bis.lstep(s,e,m); e=bis.early(s,e); s,e=bis.quotient(s,e)
    return st,worst
if __name__=='__main__':
    T=Counter(); W=[]
    with ProcessPoolExecutor(8) as ex:
        for s,w in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s; W.append(w)
    print(dict(T)); print(sorted(W,key=lambda w:w[0])[:4])
