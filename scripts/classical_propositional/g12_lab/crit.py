"""Clean and Ordered (the G8k criteria, read off the inputs) against agreement and contact, for contracted or partly unused cut formulas."""
import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, check_g8h as c, check_g8k as k, hughes_cut as h
def job(part):
    rng=random.Random(2*1207+part); roots=g.pool(rng,1500,.5); st=Counter(); ex=[]
    for idx,cut in enumerate(g.cuts(rng,roots,4000,lambda *cut: not k.single(*cut))):
        if idx%500==0: print('part',part,'draw',idx,flush=True)
        s,old=h.encode(*cut),c.earlier(*cut); new=h.results(s,early=True,limit=48)
        if new is None: continue
        good=[c.among(z,old) for z in new]; cover=all(c.among(z,new) for z in old)
        agree=all(good) and cover; contact=any(good)
        st['both use same leaves %d agree %d contact %d' %
           (g.two_sided(*cut),agree,contact)] += 1
        cl,od=k.clean(*cut),k.orderly(*cut)
        st['clean %s agree %s'%(cl,agree)]+=1; st['ordered %s contact %s'%(od,contact)]+=1
        x,i,y,j=cut
        def feature(x,i):
            paths = [x.site[u][1:] for u in x.fibre(i)]
            count = lambda f: 1 if h.literal(f) else count(f[1])+count(f[2])
            return ('+' if len(paths)>len(set(paths)) else '=') + ('-' if len(set(paths))<count(x.seq[i]) else '')
        st['%s/%s clean %d ordered %d agree %d contact %d' %
           (feature(x,i),feature(y,j),cl,od,agree,contact)] += 1
        if cl!=agree and len(ex)<2: ex.append(('clean',cl,'agree',agree,cut))
    return st,ex
if __name__=='__main__':
    T=Counter(); E=[]
    with ProcessPoolExecutor(2) as ex:
        for s,e in ex.map(job,range(4)): T+=s; E+=e
    for q,v in sorted(T.items()): print(v,q)
    for e in E[:3]:
        x,i,y,j=e[4]; print(e[:4],x.seq,i,sorted(x.site.items()),sorted(map(sorted,x.edges)),'|',y.seq,j,sorted(y.site.items()),sorted(map(sorted,y.edges)))
