import sys,random
import _paths
from collections import Counter
import check_g12 as g, check_g8h as c, check_g8k as k, hughes_cut as h
rng=random.Random(2*1207+0); roots=g.pool(rng,1500,.5); st=Counter(); shown=Counter()
for cut in g.cuts(rng,roots,4000,lambda *cut: not k.single(*cut)):
    s,old=h.encode(*cut),c.earlier(*cut); new=h.results(s,early=True,limit=48)
    if new is None: continue
    good=[c.among(z,old) for z in new]; cover=all(c.among(z,new) for z in old)
    v='agreement' if all(good) and cover else 'contact only' if any(good) else 'no contact'
    x,i,y,j=cut
    tx,ty=g.touched(x,i),g.touched(y,j)
    from check_g8h import places
    lv=places(x.seq[i])
    feat=('X misses a leaf' if tx!=lv else '')+(' Y misses a leaf' if ty!=lv else '')
    nx=Counter(x.site[u][1:] for u in x.fibre(i)); ny=Counter(y.site[u][1:] for u in y.fibre(j))
    feat+=(' X uses a leaf twice' if any(v>1 for v in nx.values()) else '')+(' Y uses a leaf twice' if any(v>1 for v in ny.values()) else '')
    st[v,feat.strip()]+=1
    if v!='agreement' and shown[v]<2:
        shown[v]+=1; print(v,'|',x.seq,i,sorted(x.site.items()),sorted(map(sorted,x.edges)),'|',y.seq,j,sorted(y.site.items()),sorted(map(sorted,y.edges)),'| early',[c.links(z) for z in new],'G8b',[c.links(z) for z in old])
for q,v in sorted(st.items(),key=repr): print(v,q)
