"""When a fixed choice at the other roots is clean after one active step,
can both sides of a second active literal stay clean? What if there is
a bypass? Distinguish all pairs by the presence of each kind of witness."""
from collections import Counter
import random
import bis, fast as F, gen2
from keep2 import at
from switches import supports
from every_clause import verdict

def check(draws=1100):
    rng=random.Random(12562); stats=Counter()
    for draw in range(draws):
        n = rng.randrange(2,7)
        A = gen2.formula(rng,n)
        lab = {i: rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.5,1)),rng.choice((.5,1)))
        if s is None or s.n>32: continue
        stats['inputs']+=1
        e=bis.early(s,[True]*s.n); trace=[]; active=0
        while s.cuts and active<2:
            E={i for i in range(s.n) if e[i]}
            moves=[]
            for z,b in F.moves(s):
                if F.size(s,(z,b))>1100: continue
                hit=b is not None and any(at(s,range(s.n),z,t) for t in [0,1])
                if hit and not at(s,E,z,0): continue
                moves.append((z,b,hit))
                if not hit or b==1: continue
                C=supports(s,E,z)
                for w,r,h,g in C:
                    stats[(active,'bypass' if w else 'required','red' if r else 'white',
                           'red-sides',int(h[0])+int(g[0]),'touch',int(h[2])+int(g[2]))]+=1
                for q in (0,1):
                    dead=any(i not in E and at(s,[i],z,q) for i in F.side(s,z,q))
                    if active and not all(r or (w and dead) or (h[2] and g[2] and (h[0] or g[0]))
                                         for w,r,h,g in C):
                        stats['test insufficient']+=1
                        t,f=bis.lstep(s,e,(z,q))
                        v=verdict(t,bis.early(t,f))
                        stats['test insufficient',v]+=1
                        if stats['test insufficient']<3: print(draw,trace,s.seq,z,q,dead,C[:6],flush=True)
            if not moves: break
            z,q,hit=rng.choice(moves)
            trace.append((z,q,hit))
            s,e=bis.lstep(s,e,(z,q))
            s,e=bis.quotient(s,bis.early(s,e)); active+=int(hit)
    for k,v in sorted(stats.items(),key=repr): print(v,k)
if __name__=='__main__': check()
