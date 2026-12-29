"""Necessary support for a positive tight suffix. Every carried endpoint at a
pending leaf eventually uses an opposite endpoint at that very leaf."""
from collections import Counter
import random
import bis, fast as F, gen2
from paint import paint
from keep2 import at
from switches import flat

def sieve(s,e):
    t=F.St({r:flat(a) if r in s.cuts else a for r,a in s.seq.items()},s.cuts,s.loc,s.adj)
    use=[i for i,b in enumerate(e) if b]
    while True:
        loc={a for i in use for a in s.loc[2*i:2*i+2]}
        ok=[i for i in use if all(r not in s.cuts or (r,(1-p[0],)+p[1:]) in loc
             for r,p in s.loc[2*i:2*i+2])]
        new=[ok[i] for i in F.alive(F.keep(t,ok))]
        if len(new)==len(use):return new
        use=new

def inspect(s,e,hist,st):
    if len(hist)<2:return
    active=sum(q is not None for z,q in hist)
    p=paint(s,e)
    use=sieve(s,p)
    reach={r for i in use for r,b in s.loc[2*i:2*i+2] if r in s.cuts}
    forced={r for r in s.cuts if any(t==r for t,b in s.loc)}
    hits={r for i,h in enumerate(e) if h for r,b in s.loc[2*i:2*i+2] if r in s.cuts}
    st[active,'use',bool(use),bool(reach),'all active',hits==forced]+=1
    if active and use and (hits==forced or reach):
        print('case',hist,s.seq,'survivors',use,'reaches',reach,'silent',forced-hits,flush=True)
    has_clear_host=True
    for r in forced-reach:
        paths={b[1:] for t,b in s.loc if t==r}
        for a in paths:
            sides=[[i for i in range(s.n) if (r,(q,)+a) in s.loc[2*i:2*i+2]] for q in [0,1]]
            if not all(sides) or not any(all(p[i] for i in l) for l in sides):
                has_clear_host=False
    if use and has_clear_host:st['host criterion',active]+=1

def check(draws=1800):
    st = Counter()
    rng=random.Random(12571)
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
