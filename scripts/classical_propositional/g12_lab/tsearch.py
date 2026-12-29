"""Guided random search for tight runs of real inputs. Only inputs in which every leaf that is touched is touched from both sides."""
import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
def leaves(t): return [t] if isinstance(t,int) else leaves(t[1])+leaves(t[2])
def paths(t,p=()):
    return [p] if isinstance(t,int) else paths(t[1],p+(0,))+paths(t[2],p+(1,))
def sides(s):
    z=s.cuts[0]
    tx={p[1:] for q,p in s.loc if q==z and p[0]==0}; ty={p[1:] for q,p in s.loc if q==z and p[0]==1}
    return tx,ty
def guided(rng,s,cap,greedy):
    """one run. Returns (tight, moves, dead hosts list) or None"""
    e=bis.early(s,[True]*s.n); ms=[]; bad=[]
    while s.cuts:
        s,e=bis.quotient(s,e)
        if s.n>cap: return None
        opts=[]
        for m in F.moves(s):
            z,q=m
            if q is None: opts.append((m,0)); continue
            hosts=[i for i in F.side(s,z,q) if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]
            if not hosts:
                # untouched, or touched from the other side only
                other=[i for i in F.side(s,z,1-q) if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]
                opts.append((m,len(other)))
            else: opts.append((m,sum(1 for i in hosts if not e[i])))
        good=[m for m,d in opts if d==0]
        if good and rng.random()<greedy: m=rng.choice(good); d=0
        else: m,d=rng.choice(opts)
        if d: bad.append((m,d))
        if m[1] is not None and F.size(s,m)>cap*8 or 3*s.n>cap*8 and m[1] is None: return None
        ms.append(m); s,e=bis.lstep(s,e,m); e=bis.early(s,e)
        if not any(e): raise Exception('empty')
    f=F.alive(s); return all(e[i] for i in f),ms,bad
def job(a):
    part,secs,nmin,nmax,cap,tries=a; rng=random.Random(part*7919+nmax); st=Counter(); t0=time.time(); found=[]
    while time.time()-t0<secs:
        n=rng.randrange(nmin,nmax+1); A=gen2.formula(rng,n)
        L={l:rng.choice((1,-1,2,-2,3,-3)[:rng.choice((2,4,6))]) if rng.random()<.8 else 10+l for l in range(n)}
        s=gen2.sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
        if s is None: continue
        tx,ty=sides(s)
        if tx!=ty: st['one-sided leaf']+=1; continue
        st['inputs t=%d'%len(tx)]+=1
        for _ in range(tries):
            r=guided(rng,s,cap,.9)
            if r is None: st['too big']+=1; continue
            st['runs t=%d'%len(tx)]+=1
            if not r[2]: st['runs without dead hosts t=%d'%len(tx)]+=1
            if r[0]:
                st['TIGHT t=%d, dead hosts at %d leaves'%(len(tx),len(r[2]))]+=1
                found.append((len(tx),s.n,repr(A),repr(L),r[1],r[2],repr((s.seq,s.cuts,s.loc,s.adj))))
    found.sort(key=lambda q:(q[0],len(q[5]),q[1]))
    return st,found[:3]
if __name__=='__main__':
    secs,nmin,nmax,cap,tries=map(int,sys.argv[1:6]); T=Counter(); E=[]
    with ProcessPoolExecutor(8) as ex:
        for st,f in ex.map(job,[(i,secs,nmin,nmax,cap,tries) for i in range(8)]): T+=st; E+=f
    for q,v in sorted(T.items()): print(q,v)
    E.sort(key=lambda q:(len(q[5]),q[0],q[1]))
    for e in E[:4]: print(*e[:6],sep='\n   '); print('   ',e[6][:1500])
