"""Close the red marks under context bisimulation, ignoring adjacency at pending cuts.
Can every pending alternative produce a painted link?"""
from collections import Counter
import random
import bis, fast as F, gen2
from keep2 import at
from every_clause import resolved
from switches import supports

def paint(s,e):
    visible=[0 if s.loc[t][0] in s.cuts else a for t,a in enumerate(s.adj)]
    t=F.St(s.seq,s.cuts,s.loc,visible)
    col0 = [tuple(sorted((s.loc[2*i],s.loc[2*i+1]))) for i in range(s.n)]
    ids={}; col=[ids.setdefault(c,len(ids)) for c in col0]
    while True:
        prev=len(ids)
        sig=[]
        for i in range(s.n):
            marks=[]
            for j in (2*i,2*i+1):
                a=t.adj[j]
                nb=set()
                while a:
                    b=a&-a; k=b.bit_length()-1
                    nb.add((t.loc[k],col[k//2])); a^=b
                marks.append((t.loc[j],frozenset(nb)))
            sig.append((col[i],tuple(sorted(marks))))
        ids={}; col=[ids.setdefault(c,len(ids)) for c in sig]
        if len(ids)==prev: break
    red={k for i,k in enumerate(col) if not e[i]}
    return [k not in red for k in col]

def inspect(s,e,hist,st):
    if len(hist)<2:return
    p=paint(s,e)
    assert all(not b or a for a,b in zip(e,p))
    active=sum(q is not None for z,q in hist)
    R=list(resolved(s))
    C=[cs for cs,D in R if not any(not p[i] for i in D)]
    if not C:
        st['all',active]+=1
        return
    st['some',active,len(hist)]+=1
    if len(C)==len(R):raise AssertionError('loss')
    # is a side fully painted whenever a leaf is active?
    for z in s.cuts:
        E={i for i,b in enumerate(e) if b}
        if not F.lit(s.seq[z][1]) or not at(s,E,z,0):continue
        W={i for i,b in enumerate(p) if b}
        covered=not all(at(s,W,z,q) for q in (0,1))
        t=supports(s,W,z)
        skips=any(r for w,r,H,G in t)
        bypass=any(w for w,r,H,G in t)
        both=any(H[2] and G[2] and (H[0] or G[0]) for w,r,H,G in t)
        for q in (0,1):
            marked=any(not p[i] and at(s,[i],z,q) for i in F.side(s,z,q))
            if skips or not bypass or marked: continue
            st['blocked',active,covered,both]+=1
            if not covered or not both or st['shown']<4:
                print('case',hist,(z,q),[s.seq[k] for k in s.cuts],covered,both,flush=True)
                st['shown']+=1
    # Count clean leaves after closing under bisimulation
    counts=tuple(sorted(sum(not at(s,[i for i,v in enumerate(p) if v],z,q) for q in [0,1]) for z in s.cuts))
    st['free',active,counts]+=1


def check(draws=1200):
    st = Counter()
    rng=random.Random(12566)
    for _ in range(draws):
        n=rng.randrange(3,7)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.65,1)),rng.choice((.65,1)))
        if s is None or s.n>34: continue
        e=bis.early(s,[True]*s.n)
        st['inputs']+=1
        history=[]
        while s.cuts:
            inspect(s,e,history,st)
            if sum(x[1] is not None for x in history)>=2: break
            moves=[]
            for z,q in F.moves(s):
                if F.size(s,(z,q))>1000: continue
                if q is not None and not at(s,[i for i,v in enumerate(e) if v],z,0):continue
                dead=q is not None and any(not e[i] and at(s,[i],z,q) for i in F.side(s,z,q))
                moves.extend([(z,q)]*(1 if dead else 5))
            if not moves: break
            m=rng.choice(moves)
            history.append(m)
            s,e=bis.lstep(s,e,m)
            s,e=bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__ == '__main__':
    check()
