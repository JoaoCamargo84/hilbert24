"""Direct check without merging any copies. The two-active-step claim is false here."""
import bis, fast as F, realize3
from keep2 import at
from every_clause import resolved
from collections import Counter


def show():
    x,y,s=realize3.inp()
    e=bis.early(s,[True]*s.n)
    print('start',s.seq[s.cuts[0]],s.n,sum(e))
    assert all(e)
    for z,q in [(13,None),(15,None),(14,0),(16,1)]:
        assert (z,q) in F.moves(s)
        if q is not None:
            active=[sum(at(s,[i],z,d) and e[i] for i in F.side(s,z,d)) for d in range(2)]
            print('active',active,flush=True)
            assert all(active)
        t,w=bis.lstep(s,e,(z,q))
        assert t.loc==F.step(s,(z,q)).loc
        s,e=t,bis.early(t,w)
        c=Counter()
        for cs,D in resolved(s):
            c[any(not e[i] for i in D)]+=1
            if not any(not e[i] for i in D): clean=cs
        print((z,q),s.cuts,s.n,sum(e),c,clean if c[False] else None,flush=True)
    assert all(c[d] for d in [False,True])


if __name__=='__main__':show()
