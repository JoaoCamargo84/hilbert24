"""Abstract families. A formula tree; X-pieces are subsets of clauses, Y-pieces subsets of terms, both total.
For an order pi of the leaves: greatest family of (v,P), P valid for v, closed under: for l in P some (v',P') with P' on the
other side at l, v' = v on leaves later than l. Is the set of surviving pieces the same for all pi?"""
import sys,random,time,itertools
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
def rtree(rng,n):
    if n==1: return 'l'
    k=rng.randrange(1,n); return (rng.choice('&|'),rtree(rng,k),rtree(rng,n-k))
def number(t,c=None):
    c=c if c is not None else itertools.count()
    return next(c) if t=='l' else (t[0],number(t[1],c),number(t[2],c))
def clauses(t,op):
    """sets of leaves: at op nodes choose one side, at the others take both"""
    if isinstance(t,int): return [frozenset([t])]
    a,b=clauses(t[1],op),clauses(t[2],op)
    return a+b if t[0]==op else [x|y for x in a for y in b]
def fam(rng,cl,p,empty=False):
    out=set()
    for c in cl:
        for _ in range(rng.choice((1,1,1,2))):
            s=frozenset(x for x in c if rng.random()<p)
            if not s and not empty: s=frozenset([rng.choice(sorted(c))])
            out.add(s)
    return out
def usable(n,XF,YF,pi):
    pos={l:i for i,l in enumerate(pi)}
    fullm=(1<<n)-1
    # v bit=1 : side X. X piece valid if bits all 1
    P=[(0,p) for p in XF]+[(1,p) for p in YF]; M=[sum(1<<l for l in p) for _,p in P]
    valid=[[v for v in range(1<<n) if (v&M[k]==M[k] if P[k][0]==0 else v&M[k]==0)] for k in range(len(P))]
    alive=[set(x) for x in valid]
    later=[sum(1<<m for m in range(n) if pos[m]>pos[l]) for l in range(n)]
    ch=True
    while ch:
        ch=False
        # index: for leaf l and side s: set of restrictions v&later of alive (v,P) with l in P side s
        idx=[[set() for _ in range(2)] for _ in range(n)]
        for k,(s,p) in enumerate(P):
            for l in p:
                L=later[l]
                for v in alive[k]: idx[l][s].add(v&L)
        for k,(s,p) in enumerate(P):
            bad={v for v in alive[k] if any((v&later[l]) not in idx[l][1-s] for l in p)}
            if bad: alive[k]-=bad; ch=True
    return frozenset(P[k] for k in range(len(P)) if alive[k])
def job(a):
    part,secs,nmax=a; rng=random.Random(part*41+3); st=Counter(); t0=time.time(); ex=[]
    while time.time()-t0<secs:
        n=rng.randrange(2,nmax+1); t=number(rtree(rng,n)); 
        XF=fam(rng,clauses(t,'&'),rng.choice((.3,.5,.8,1))); YF=fam(rng,clauses(t,'|'),rng.choice((.3,.5,.8,1)))
        if len(XF)+len(YF)>40: continue
        orders=list(itertools.permutations(range(n)))
        if len(orders)>12: orders=rng.sample(orders,12)
        rs={usable(n,XF,YF,o):o for o in orders}
        st['families']+=1
        if len(rs)>1:
            st['ORDER MATTERS']+=1; ex.append((n,len(XF)+len(YF),repr(t),repr(sorted(map(sorted,XF))),repr(sorted(map(sorted,YF))),[(o,sorted((s,sorted(p)) for s,p in r)) for r,o in rs.items()]))
        r=next(iter(rs))
        if not r: st['EMPTY']+=1
        if len(r)<len(XF)+len(YF): st['some piece not usable']+=1
    return st,sorted(ex,key=lambda e:(e[0],e[1]))[:1]
if __name__=='__main__':
    tot=Counter(); secs,nm=int(sys.argv[1]),int(sys.argv[2]); exs=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(i,secs,nm) for i in range(8)]): tot+=s; exs+=e
    for q,v in sorted(tot.items()): print(q,v)
    for e in sorted(exs,key=lambda e:(e[0],e[1]))[:2]: print(*e,sep='\n   ')
