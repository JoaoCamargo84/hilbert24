"""Does a hit survive some choice of clauses on the remaining roots?"""
from collections import Counter
import random
import bis, fast as F, gen2, realize3
from keep2 import at
from switches import supports

def test(s,rng,st):
    e=bis.early(s,[True]*s.n)
    trace=[]
    while s.cuts:
        E={i for i,v in enumerate(e) if v}
        for z in s.cuts:
            if not at(s,E,z,0):continue
            C=supports(s,E,z)
            for d in (0,1):
                st['checks']+=1
                if not any(t[d+2][2] for t in C):
                    st['missing']+=1
                    if st['missing']<4:
                        print('missing',trace,s.seq,z,d,C[:5],flush=True)
        moves=[m for m in F.moves(s) if F.size(s,m)<=1200 and
               (m[1] is None or at(s,E,m[0],0))]
        if not moves:return
        m=rng.choice(moves)
        trace.append(m)
        s,e=bis.lstep(s,e,m)
        s,e=bis.quotient(s,bis.early(s,e))

def check():
    rng=random.Random(12575)
    st=Counter()
    for _ in range(40):test(realize3.inp()[2],rng,st)
    for _ in range(3000):
        n=rng.randrange(3,7)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,1,1)
        if s is None or s.n>36:continue
        st['inputs']+=1
        test(s,rng,st)
    print(dict(st))

if __name__=='__main__':check()
