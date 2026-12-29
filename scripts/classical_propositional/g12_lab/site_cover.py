"""At some leaf site, does every choice containing it have a mark?"""
from collections import Counter
import bis,fast as F,gen2,random,realize3,strict
from every_clause import resolved
from keep2 import at

def test(s,rng,st,hard):
    trace=[]
    e=bis.early(s,[True]*s.n)
    while s.cuts:
        if len(trace)>=2:
            red=set();clean=set();all_=True
            for cs,D in resolved(s):
                t=any(not e[i] for i in D)
                all_ &=t
                for r,ps in zip(s.cuts,cs):
                    (red if t else clean).update((r,p) for p in ps)
            k=sum(q is not None for z,q in trace)
            st['site',k,all_,bool(red-clean)]+=1
            if not red-clean and not all_ and st['show']<3:
                st['show']+=1; print('failed',trace,[s.seq[r] for r in s.cuts],flush=True)
            if all_:break
        E={i for i,v in enumerate(e) if v}
        ms=[m for m in F.moves(s) if F.size(s,m)<1500 and (m[1] is None or at(s,E,m[0],0))]
        opt=set(strict.opts(s,e)[0])
        ok=[m for m in ms if m in opt]
        if not ms:break
        m=rng.choice(ok if ok and hard else ms+4*ok)
        trace.append(m)
        s,e=bis.lstep(s,e,m)
        s,e=bis.quotient(s,bis.early(s,e))

def check():
    rng=random.Random(12578);st=Counter()
    for _ in range(80):test(realize3.inp()[2],rng,st,True)
    print('bridge',dict(st),flush=True)
    st=Counter()
    for _ in range(1800):
        n=rng.randrange(3,7); A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.65,1)),rng.choice((.65,1)))
        if s is None or s.n>35:continue
        st['inputs']+=1;test(s,rng,st,False)
    print('random',dict(st))

if __name__=='__main__':check()
