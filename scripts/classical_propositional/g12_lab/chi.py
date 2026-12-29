"""chi = links - joins (Mix number + 1) of early results and of all outcomes of small Mix-free cuts."""
import sys,random,time
sys.path.insert(0,'.')
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import fast as F
from gen2 import formula,sample
from conn import comps
def joins(s):
    """sum over conjunction occurrences of the number of components of the tokens below it"""
    tot=0; roots={}
    for t,(r,p) in enumerate(s.loc): roots.setdefault(r,[]).append(t)
    def go(f,ts,k):
        nonlocal tot
        if F.lit(f) or not ts: return
        if f[0]=='&':
            left=set(ts)
            while left:
                a=left.pop(); st=[a]; tot+=1
                while st:
                    m=s.adj[st.pop()]
                    while m:
                        l=m&-m; v=l.bit_length()-1; m^=l
                        if v in left: left.discard(v); st.append(v)
        for i in (0,1): go(f[1+i],[t for t in ts if s.loc[t][1][k]==i],k+1)
    for r,ts in roots.items(): go(s.seq[r],ts,0)
    return tot
def early(s,B,out):
    if not s.cuts: out.add((s.n-joins(s),len(comps(s)),s.n)); return True
    for m in F.moves(s):
        if F.size(s,m)>B: return False
        if not early(F.hub(F.step(s,m)),B,out): return False
    return True
def mixed(s,B,out):
    if not s.cuts: h=F.hub(s); out.add((h.n-joins(h),len(comps(h)),h.n)); return True
    for m in F.moves(s):
        if F.size(s,m)>B: return False
        t=F.step(s,m); h=F.alive(t)
        if not mixed(F.keep(t,h),B,out): return False
        if len(h)<t.n and not mixed(t,B,out): return False
    return True
def job(a):
    part,secs,B,nmax,mx=a
    rng=random.Random(part*101+9); st=Counter(); ce=Counter(); cl=Counter(); t0=time.time()
    while time.time()-t0<secs:
        n=rng.randrange(2,nmax+1); A=formula(rng,n)
        L={l:rng.choice((1,-1,2,-2)) if rng.random()<.6 else 10+l for l in range(n)}
        s0=sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
        if s0 is None or s0.n>mx: continue
        st['start chi %d'%(s0.n-joins(s0))]+=1
        e=set(); o=set()
        if not early(s0,B,e) or not mixed(s0,B,o): st['big']+=1; continue
        st['inputs']+=1
        E={q[0] for q in e}; O={q[0] for q in o}
        for q in E: ce[q]+=1
        for q in O-E: cl[q]+=1
        st['max chi outcomes %s early'%('>' if max(O)>max(E) else '=')]+=1
        st['chi - components: early values %s'%sorted({q[0]-q[1] for q in e})[:4]]+=1
    return st,ce,cl
if __name__=='__main__':
    secs,B,nm,mx=map(int,sys.argv[1:5]); T=[Counter(),Counter(),Counter()]
    with ProcessPoolExecutor(8) as ex:
        for r in ex.map(job,[(i,secs,B,nm,mx) for i in range(8)]):
            for a,b in zip(T,r): a.update(b)
    for q,v in sorted(T[0].items(),key=lambda z:-z[1])[:25]: print(q,v)
    print('early chi',sorted(T[1].items())[:40]); print('other outcomes chi',sorted(T[2].items())[:40])
