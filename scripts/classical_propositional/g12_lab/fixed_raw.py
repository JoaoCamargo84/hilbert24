"""Test coverage of pending roots when a full lifting part avoids all of them, using the original marks."""
from collections import Counter
import random
import bis, fast as F, gen2
from keep2 import at

def inspect(s,e,hist,st):
    if hist[-1][1] is None:return
    p=e
    off=[i for i in range(s.n) if all(r not in s.cuts for r,b in s.loc[2*i:2*i+2])]
    H=F.alive(F.keep(s,off))
    fixed=bool(H)
    dead=any(not p[off[i]] for i in H)
    roots={r:[] for r in s.cuts}
    for i,(r,b) in enumerate(s.loc):
        if r in roots:
            roots[r].append((b[0],p[i//2]))
    conflict=any(len({q for q,w in ls if w})==2 for ls in roots.values())
    full=all(not ls or any(w for q,w in ls) for ls in roots.values())
    mono=all((not ls or any(all(v for q,v in ls if q==j) and any(q==j for q,v in ls) for j in (0,1))) for ls in roots.values())
    def empty(s,r,p=()):
        f=s.seq[r]
        for a in p:f=f[1+a]
        if F.lit(f):return [p]
        return empty(s,r,p+(0,))+empty(s,r,p+(1,))
    L=[(r,a[1:]) for r in s.cuts for a in empty(s,r,(0,))]
    both=all(len({b[0] for r,b in s.loc if r==z and b[1:]==a})!=1 for z,a in L)
    some=any(any(w for q,w in ls) for ls in roots.values())
    level=any(all(v for q,v in ls if q==j) and any(q==j for q,v in ls) for j in (0,1) for ls in roots.values())
    if fixed: st['fixed','full',full,'mono',mono,'both',both,'alive',some,'entire',level]+=1
    if not fixed and mono: st['unmarked all',both]+=1
    if fixed and not dead and full and st['shown']<8:
        print('possible',hist,[(r,s.seq[r]) for r in s.cuts],roots,'mono',mono,'both',both,flush=True)
        st['shown']+=1

def check(draws=4000):
    st = Counter()
    rng=random.Random(12569)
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
            if history and history[-1][1] is not None:
                inspect(s,e,history,st)
                break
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
