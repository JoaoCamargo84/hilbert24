"""Test queries on single input terms and pairs against a matched reduction.
Path queries use only the input incidence and syntax. The graph is an oracle
for the test, and is not an argument of any path query.
"""
from collections import Counter
import random

import _paths
from g12_paths import probes
import fast as F
import gen2


def inspect(data,rng,st,policy):
    def positive(t):
        r,p=data.loc[t]
        f=data.seq[r]
        for i in p: f=f[1+i]
        return f>0
    order=[t^int(positive(t&~1)) for t in range(len(data.loc))]
    assert all(positive(t)==(i%2) for i,t in enumerate(order))
    data=F.St(data.seq,data.cuts,[data.loc[i] for i in order],
        [sum(1<<j for j,t in enumerate(order) if (data.adj[i]>>t)&1) for i in order])
    loc,near,words,missing=probes(data)
    w=()
    s=data
    while True:
        l=words(w)
        assert len(l)==s.n
        for t in range(len(s.loc)):
            assert loc(l[t//2],t%2)==s.loc[t]
            for j in range(len(s.loc)):
                assert near(l[t//2],t%2,l[j//2],j%2)==bool(s.adj[t]>>j&1),(w,t,j,l[t//2],l[j//2],s.loc[t],s.loc[j])
        st['prefix']+=1
        st['pairs']+=4*s.n*s.n
        bad=[i for i in range(s.n) if missing(w,s.seq,l[i])]
        assert bool(bad)==(s.n!=len(F.alive(s)))
        if bad and (not s.cuts or rng.random()<policy):
            i=rng.choice(bad)
            w+=((None,'exclude',l[i]),)
            assert i not in F.alive(s)
            s=F.keep(s,[j for j in range(s.n) if i!=j])
            st['excluded']+=1
            continue
        if not s.cuts:
            st['full']+=1
            return
        m=rng.choice(F.moves(s))
        if F.size(s,m)>55:
            st['cap']+=1
            return
        c,q=m
        if q is None: w+=((c,'branch',(int(s.seq[c][1][0]=='&'),max(s.seq)+1)),)
        else: w+=((c,q,None),)
        s=F.step(s,m)


def sample(draws=145):
    rng=random.Random(12561)
    st=Counter()
    for _ in range(draws):
        n=rng.randrange(2,5)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.5,1)),rng.choice((.5,1)))
        if s is None or s.n>30: continue
        st['inputs']+=1
        for policy in (0,.5,1): inspect(s,rng,st,policy)
    print(dict(st))


if __name__=='__main__': sample()
