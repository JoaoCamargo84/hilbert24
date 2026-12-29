"""Which red witnesses use one pending root?"""
import random
from collections import Counter

import bis
import fast as F
import gen2
from keep2 import at
from prefix import extra
from switches import clauses, flat
def ordinary(s,ls):
    return {ls[k] for k in F.alive(F.keep(s,ls))}


def study(s,e,st,trace):
    if all(e) or not extra(s,e): return
    E={i for i,v in enumerate(e) if v}
    st['active']+=1
    red=[i for i,v in enumerate(e) if not v]
    tests={'unrestricted':set(F.alive(s))-E, 'pure':ordinary(s,red)}
    for z in s.cuts:
        for q in (0,1):
            sub=F.side(s,z,q)
            t=F.keep(s,list(range(s.n)))
            t.seq=dict(t.seq)
            t.seq[z]=('|',*s.seq[z][1:])
            tests['one']=tests.get('one',False) or bool(ordinary(t,sub)-E)
            tests['onepure']=tests.get('onepure',False) or bool(ordinary(t,[i for i in sub if not e[i]]))
        for paths in clauses(s.seq[z]):
            t=F.St(dict(s.seq),s.cuts,s.loc,s.adj)
            t.seq[z]=flat(t.seq[z])
            keep=[i for i in range(t.n) if all(r==z and p in paths or r not in s.cuts for r,p in s.loc[2*i:2*i+2])]
            tests['local']=tests.get('local',False) or bool(ordinary(t,keep)-E)
            tests['localpure']=tests.get('localpure',False) or bool(ordinary(t,[i for i in keep if not e[i]]))
    for k,v in tests.items():
        if v: st[k]+=1
    if not tests['one']:
        st['multiple']+=1
        st['multiple',len(trace)]+=1
        if st['multiple']==1: print('several',s.seq,trace,flush=True)
    if not tests['onepure'] and not tests['unrestricted']:
        st['no single pure or full']+=1
    if not tests['localpure'] and not tests['unrestricted']:
        st['no local pure or full']+=1
        if st['no local pure or full']==1: print('no pure',s.seq,trace,flush=True)
    if len(trace)==2 and not tests['localpure']:
        st['initial no local pure']+=1
        if st['initial no local pure']==1: print('second',s.seq,trace,flush=True)


def check(draws=550):
    rng=random.Random(12557)
    st=Counter()
    for _ in range(draws):
        n=rng.randrange(2,7)
        A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.5,1)),rng.choice((.5,1)))
        if s is None or s.n>40: continue
        st['inputs']+=1
        e=bis.early(s,[True]*s.n)
        trace=[]
        while s.cuts:
            study(s,e,st,trace)
            T=[m for m in F.moves(s) if F.size(s,m)<1400 and (m[1] is None or at(s,[i for i,v in enumerate(e) if v],m[0],0))]
            if not T: break
            m=rng.choice(T)
            trace.append(m)
            s,e=bis.lstep(s,e,m)
            s,e=bis.quotient(s,bis.early(s,e))
    print(dict(st))


if __name__=='__main__':
    check()
