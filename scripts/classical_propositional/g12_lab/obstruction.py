"""Search specifically for the necessary literal obstruction in insensitive_loss."""
from collections import Counter
import random

import bis
import fast as F
import gen2
from keep2 import at
from prefix import resolves, extra
from switches import supports


def block(s,e,m):
    z,q=m
    if q is None: return False
    if not at(s,[i for i,v in enumerate(e) if v],z,0): return False
    if any(not e[i] and at(s,[i],z,q) for i in F.side(s,z,q)): return False
    reach = skip = False
    for t,ls,D in resolves(s):
        if any(not e[i] for i in D): reach=True
        if not D: continue
        keep=[i for i in D if all(r!=z for r,p in s.loc[2*i:2*i+2])]
        A=F.alive(F.keep(t,keep))
        if any(not e[keep[k]] for k in A): return False
        if A: skip=True
    return reach and skip


def study(s,e,m,st,trace):
    if not block(s,e,m): return
    z,q=m
    st['block']+=1
    st['history',sum(b==None for _,b,_ in trace),sum(b!=None for _,b,_ in trace),sum(d for _,_,d in trace)]+=1
    E = {i for i,v in enumerate(e) if v}
    C=supports(s,E,z)
    S=[(a,p[q],p[1-q]) for a,b,*p in C]
    if all(a for a,H,G in S): st['always optional']+=1
    if any(not a and G[0] for a,H,G in S): st['forced extra']+=1
    if all(G[0] for a,H,G in S): st['universal extra']+=1
    if any(G[2] and not G[0] for a,H,G in S): st['guest without extra']+=1
    if any(H[2] and G[2] and (G[0] or H[0]) for a,H,G in S): st['compatible']+=1
    else: st['no compatible']+=1
    if any(H[0] for a,H,G in S): st['host extra']+=1
    if any(G[0] and not G[3] for a,H,G in S): st['no red guest link']+=1
    t,f=bis.lstep(s,e,m)
    if not extra(t,f):
        st['not carried']+=1
        if not extra(t,bis.early(t,f)):
            st['loss']+=1
            print('LOSS',trace,m,s.seq,flush=True)
    if st['block']<=5:
        print('block',trace,m,len(s.cuts),S[:8],flush=True)


def check(draws=1650):
    rng = random.Random(12553)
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
            trace.append((z,q,dead))
            s,e=bis.lstep(s,e,(z,q))
            s,e=bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__ == '__main__':
    check()
