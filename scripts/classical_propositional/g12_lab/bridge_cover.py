"""Use the explicit contracted family with a bridge to test the support conditions."""
import random
from collections import Counter
import bis, fast as F, gen2, realize3, strict
from keep2 import at
from paint import paint
from sieve import sieve

def collect(s,e,steps,st):
    a=sum(q is not None for z,q in steps)
    if a==0: return
    from every_clause import verdict
    v=verdict(s,e)
    st[a,v]+=1
    if v=='ALL':return
    if a>=2 and st['hard']<4:
        print('not ALL after two',steps,flush=True); st['hard']+=1
    p=paint(s,e)
    k=sieve(s,p)
    reach={r for i in k for r,b in s.loc[2*i:2*i+2] if r in s.cuts}
    full=all(all(at(s,[i for i,b in enumerate(e) if b],r,q) for q in (0,1)) for r in s.cuts)
    st[a, bool(k), bool(reach),full]+=1
    if a>0 and k and full and st['printed']<4:
        st['printed']+=1
        print("HARD",steps,[s.seq[r] for r in s.cuts],len(k),len(reach),flush=True)
    if not k:return
    for z in s.cuts:
        if not F.lit(s.seq[z][1]):continue
        if z in reach:continue
        if all(any(not p[i] and at(s,[i],z,q) for i in F.side(s,z,q)) for q in range(2)):
            st['forced failure',a]+=1;return
    st['ok',a]+=1

def check():
    _,_,s0=realize3.inp()
    rng=random.Random(12573);st=Counter()
    for _ in range(90):
        s=s0
        e=bis.early(s,[True]*s.n)
        steps=[]
        while s.cuts:
            if len(steps)>=2:collect(s,e,steps,st)
            if sum(q is not None for z,q in steps)>=4:break
            ok,no=strict.opts(s,e)
            ms=ok or [x[0] for x in no]
            if not ms:break
            m=rng.choice(ms)
            if F.size(s,m)>2300:break
            steps.append(m)
            s,e=bis.lstep(s,e,m)
            s,e=bis.quotient(s,bis.early(s,e))
    print(dict(st))

if __name__=='__main__':check()
