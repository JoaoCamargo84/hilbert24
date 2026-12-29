"""Where do the opposite hosts at a block land? Test the singleton bridge condition."""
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
    C=supports(s,E,z)
    for d in (0,1):
        red=any(t[d+2][0] for t in C)
        if not red:continue
        bridges=[]
        for i in F.side(s,z,1-d):
            for u in [2*i,2*i+1]:
                if s.loc[u][0]!=z:continue
                w,p=s.loc[u^1]
                if w in s.cuts and w!=z:bridges.append((w,p))
        st['opposite bridge',d==q,bool(bridges)]+=1
        from itertools import product
        from switches import clauses
        other = [r for r in s.cuts if r!=z]
        for w,p in bridges:
            possible=False
            for selected,t in zip(product(*(clauses(s.seq[r]) for r in other)),C):
                if p not in selected[other.index(w)]:continue
                assert t[3-d][2]
                if t[d+2][0]:possible=True
            st['bridge',possible]+=1
        st['touches',any(t[d+2][0] and t[3-d][2] for t in C)]+=1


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
    rng=random.Random(12577)
    s=realize3.inp()[2]
    for _ in range(75):try_moves(s,rng,st,True)
    print('bridge',dict(st),flush=True)
    st=Counter()
    for _ in range(2200):
        n=rng.randrange(3,7)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.65,1)),rng.choice((.65,1)))
        if s is None or s.n>36:continue
        st['inputs']+=1
        try_moves(s,rng,st,False)
    print('random',dict(st))


if __name__=='__main__':check()
