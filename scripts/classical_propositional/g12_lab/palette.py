"""Close the red marks under context bisimulation, ignoring adjacency at pending cuts.
Can every pending alternative produce a painted link?"""
from collections import Counter
import random
import bis, fast as F, gen2
from keep2 import at
from every_clause import resolved
from switches import supports

from paint import paint

def inspect(s,e,hist,st):
    active=sum(q is not None for z,q in hist)
    if not active:return
    p=paint(s,e)
    C=[(r,path[0]) for j,(r,path) in enumerate(s.loc) if p[j//2] and r in s.cuts]
    kinds=set(q for r,q in C)
    conflict=any((r,1-q) in C for r,q in C)
    w=any(p)
    if active==1:
        uniform=len(kinds)<=1
        st[active,'covered',not conflict,'uniform',uniform,'none',not C]+=1
    else:
        st[active,'any white',w,'touched',bool(C),'conflict',conflict]+=1
    if (active==1 and conflict or active==2 and w) and st['shown',active]<4:
        st['shown',active]+=1
        print('case',hist,[(r,s.seq[r]) for r in s.cuts],len(C),kinds,'white',[(s.loc[2*i],s.loc[2*i+1]) for i in range(s.n) if p[i]][:6],flush=True)
    # Does every solution on a fixed clause contain a red link, or have one available?
    for cs,D in resolved(s):
        if all(not p[i] for i in D): k='pure red'
        elif all(p[i] for i in D): k='pure white'
        else: k='both'
        st[active,k]+=1
    if active==1:
        for z in s.cuts:
            if not F.lit(s.seq[z][1]) or not any(r==z for r,q in C):continue
            for q in [0,1]:
                if (z,q) not in C:continue
                if not all(e[i] or not at(s,[i],z,q) for i in F.side(s,z,q)): continue
                st['live']+=1
                if any(not p[i] and at(s,[i],z,q) for i in F.side(s,z,q)): st['live with twin']+=1

def check(draws=1450):
    st = Counter()
    rng=random.Random(12567)
    for _ in range(draws):
        n=rng.randrange(3,7)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.65,1)),rng.choice((.65,1)))
        if s is None or s.n>34: continue
        e=bis.early(s,[True]*s.n)
        st['inputs']+=1
        history=[]
        while True:
            inspect(s,e,history,st)
            if not s.cuts or sum(x[1] is not None for x in history)>=2: break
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
