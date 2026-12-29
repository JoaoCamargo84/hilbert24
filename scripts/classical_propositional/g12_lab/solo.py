"""Single-root supports for both sides of an actual block. Add the contracted family."""
from collections import Counter
import random
import bis
import fast as F
import gen2, realize3, strict
from keep2 import at
from switches import flat, supports
from split import freehub
from obstruction import block
from every_clause import verdict

def study(s,e,m,st,trace):
    z,q=m
    if not block(s,e,m):return
    E={i for i,v in enumerate(e) if v}
    plain=F.St({r:flat(f) if r==z else f for r,f in s.seq.items()},s.cuts,s.loc,s.adj)
    def single(d):
        take=[i for i in F.side(s,z,d) if all(r==z or r not in s.cuts for r,p in s.loc[2*i:2*i+2])]
        W=freehub(plain,take)
        return at(s,W,z,d),bool(W-E)
    H,G=single(q),single(1-q)
    C=supports(s,E,z)
    fused=any(v[2] and u[2] and (v[0] or u[0]) for w,r,v,u in C)
    forced=any(not w and (v[0] or u[0]) for w,r,v,u in C)
    st['block',H,G,forced,fused]+=1
    if (not (H[0] or G[1]) or not fused) and st['hard']<4:
        st['hard']+=1;print('case',trace,m,s.seq,H,G,fused,flush=True)
    t,f=bis.lstep(s,e,m)
    st['after',verdict(t,bis.early(t,f))]+=1

def try_moves(s,rng,st,bridge):
    e=bis.early(s,[True]*s.n)
    trace=[]
    while s.cuts:
        moves=[]
        for m in F.moves(s):
            z,q=m
            if F.size(s,m)>1200:continue
            if q is not None:
                if not at(s,[i for i,v in enumerate(e) if v],z,0):continue
                if len(trace)>1:
                    st['tested']+=1
                    study(s,e,m,st,trace)
            dead=q is not None and any(not e[i] and at(s,[i],z,q) for i in F.side(s,z,q))
            moves.extend([m]*(1 if dead else 5))
        if not moves:break
        if bridge:
            green=set(strict.opts(s,e)[0])
            moves=[m for m in moves if m in green] or moves
        m=rng.choice(moves)
        trace.append(m)
        s,e=bis.lstep(s,e,m)
        s,e=bis.quotient(s,bis.early(s,e))


def check():
    st=Counter()
    rng=random.Random(12574)
    s=realize3.inp()[2]
    for _ in range(180):try_moves(s,rng,st,True)
    print('bridge',dict(st),flush=True)
    st=Counter()
    for _ in range(3200):
        n=rng.randrange(3,7)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.65,1)),rng.choice((.65,1)))
        if s is None or s.n>36:continue
        st['inputs']+=1
        try_moves(s,rng,st,False)
    print('random',dict(st))


if __name__=='__main__':check()
