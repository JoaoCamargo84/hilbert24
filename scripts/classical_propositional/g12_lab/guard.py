"""Search specifically for the necessary literal obstruction in insensitive_loss."""
from collections import Counter
import random

import bis
import fast as F
import gen2
from keep2 import at
from prefix import extra
from obstruction import block
from switches import supports


def study(s,e,m,st,trace):
    if not block(s,e,m): return
    z,q=m
    st['block']+=1
    E = {i for i,v in enumerate(e) if v}
    C=supports(s,E,z)
    S=[(a,p[q],p[1-q]) for a,b,*p in C]
    pre=sum(a[3] for a in trace)
    st['previous active',pre]+=1
    st['cylinder', all(H[0] for a,H,G in S), all(G[0] for a,H,G in S)]+=1
    st['some forced',any(not a and G[0] for a,H,G in S)]+=1
    st['z alone', bool(central(s,e,z))]+=1
    if st['block']<=7: print('block',trace,m,len(s.cuts),[tuple(int(x) for x in (a,H[0],G[0],H[2],G[2],H[3],G[3])) for a,H,G in S[:12]],flush=True)

def central(s,e,z):
    from switches import flat
    t=F.St({r:flat(v) if r==z else v for r,v in s.seq.items()},s.cuts,s.loc,s.adj)
    ls=[i for i in range(s.n) if not e[i] and all(r==z or r not in s.cuts for r,p in s.loc[2*i:2*i+2])]
    return F.alive(F.keep(t,ls))

def check(draws=3600):
    rng = random.Random(12563)
    st=Counter()
    for _ in range(draws):
        n=rng.randrange(3,8)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.65,1)),rng.choice((.65,1)))
        if s is None or s.n>45: continue
        st['inputs']+=1
        e=bis.early(s,[True]*s.n)
        trace=[]
        while s.cuts:
            moves=[]
            for m in F.moves(s):
                z,q=m
                if F.size(s,m)>1800: continue
                if q is not None:
                    if any(at(s,range(s.n),z,d) for d in range(2)) and not at(s,[i for i,v in enumerate(e) if v],z,0): continue
                    if len(trace)>1:
                        st['tested']+=1
                        study(s,e,m,st,trace)
                dead=q is not None and any(not e[i] and at(s,[i],z,q) for i in F.side(s,z,q))
                moves.extend([(z,q,dead)]*(1 if dead else 5))
            if not moves:
                st['stop']+=1
                break
            z,q,dead=rng.choice(moves)
            trace.append((z,q,dead,q is not None and at(s,range(s.n),z,0)))
            s,e=bis.lstep(s,e,(z,q))
            s,e=bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__ == '__main__':
    check()
