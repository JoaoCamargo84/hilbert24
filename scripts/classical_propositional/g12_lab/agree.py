"""Agreement and contact for Mix-free cuts that contract the cut formula or skip a leaf, by features of the inputs."""
import sys,random,time
import _paths
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
import check_g8h as c, check_g8k as k, hughes_cut as h
from compound_cut import hub,dual
def blocks(g,z):
    """for each connective of root z: (path, op, number of components of the tokens at it), and tokens per leaf"""
    at={u:g.site[u][1:] for u in g.fibre(z)}; nb=defaultdict(set)
    for e in g.edges:
        a,b=tuple(e)
        if a in at and b in at: nb[a].add(b); nb[b].add(a)
    out=[]
    def go(f,p):
        us=[u for u in at if at[u][:len(p)]==p]
        if h.literal(f): out.append((p,'l',len(us))); return
        left=set(us); n=0
        while left:
            st=[left.pop()]; n+=1
            while st:
                for v in nb[st.pop()]:
                    if v in left: left.discard(v); st.append(v)
        out.append((p,f[0],n)); go(f[1],p+(0,)); go(f[2],p+(1,))
    go(g.seq[z],()); return out
def feats(x,i,y,j):
    a,b=blocks(x,i),blocks(y,j)
    conj=max([n for p,o,n in a+b if o=='&'],default=0)
    unused=any(n==0 for p,o,n in a+b if o=='l')
    lx=[n for p,o,n in a if o=='l']; ly=[n for p,o,n in b if o=='l']
    both=[(m,n) for m,n in zip(lx,ly)]
    return ('blocks at & <= 1' if conj<=1 else 'some & twice')+(', a leaf unused' if unused else ''),tuple(both)
def mx(g):
    return c.links(g)-1-sum(n for z in range(len(g.seq)) for p,o,n in blocks(g,z) if o=='&')
def job(a):
    part,secs=a; rng=random.Random(part*77+5); st=Counter(); ex=defaultdict(list); t0=time.time()
    cuts=k.small_cuts()[part::8] if part<8 else []
    src=iter(cuts)
    def rand():
        while time.time()-t0<secs:
            r=k.grow(rng,rng.randrange(1,4),rng.random()<.5)
            if r: yield r
    pool=defaultdict(list)
    def draw():
        for q in cuts: yield q
        while time.time()-t0<secs:
            g=k.grow(rng,rng.randrange(1,4),rng.random()<.6)
            if g is None: continue
            for i,f in enumerate(g.seq):
                if h.literal(f): continue
                pool[f].append((g,i))
                if pool.get(dual(f)):
                    y,j=rng.choice(pool[dual(f)])
                    yield (g,i,y,j) if f[0]=='|' else (y,j,g,i)
    for cut in draw():
        if time.time()-t0>secs: break
        if k.single(*cut): st['single']+=1; continue
        if c.links(cut[0])+c.links(cut[2])>6: continue
        s,old=h.encode(*cut),c.earlier(*cut)
        new=h.results(s,early=True,limit=48)
        if new is None: st['beyond']+=1; continue
        good=[c.among(g,old) for g in new]; cov=all(c.among(g,new) for g in old)
        v='AGREE' if all(good) and cov else 'contact' if any(good) else 'none'
        if all(good) and not cov: v='early only some of G8b'
        ft,both=feats(*cut); m=max(map(mx,new))
        st[(ft,v)]+=1; ex[(ft,v)].append((c.links(cut[0])+c.links(cut[2]),both,m,len(new),len(old),tuple(cut[0].seq),cut[1],tuple(cut[2].seq),cut[3]))
        mo=max(map(mx,old)); st['G8b result with Mix']+=mo>0
        if all(good) and m: st['AGREE but Mix']+=1
        if not all(good) and not m: st[('not all good though no early result needs Mix',v)]+=1
    return st,{q:sorted(v,key=lambda z:(z[0],repr(z)))[:3] for q,v in ex.items()}
if __name__=='__main__':
    secs=int(sys.argv[1]); T=Counter(); E=defaultdict(list)
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(i,secs) for i in range(8)]):
            T+=s
            for q,v in e.items(): E[q]+=v
    for q,v in sorted(T.items(),key=lambda z:repr(z[0])): print(v,q)
    for q,v in sorted(E.items(),key=repr):
        print(q)
        for z in sorted(v,key=lambda z:(z[0],repr(z)))[:4]: print('    ',z)
