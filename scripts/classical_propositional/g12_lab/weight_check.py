"""Compare both of the independent Opus probes to the uncompressed states.
The old sample has 308 inputs, including cases with gaps and contractions.
Follow all orders. Avoid quotienting for the reference calculation."""
from collections import Counter
import fast as F
import bis
import sizes
import every_clause as E
import check_g8k as k
import hughes_cut as h
from keep2 import at


def check(start, stats):
    out = sizes.table(start)
    n = 0
    def go(s,e,ms,two,clean):
        nonlocal n
        if not s.cuts:
            a,b=sum(e),len(F.alive(s))
            assert out[ms]==(a,b),(ms,out[ms],(a,b))
            n+=1
            return
        for m in F.moves(s):
            t,f=bis.lstep(s,e,m)
            f=bis.early(t,f)
            z,q=m
            both=two
            valid=clean
            if q is not None:
                p=[at(s,F.side(s,z,d),z,d) for d in (0,1)]
                valid &= (bool(p[0])==bool(p[1]))
                both+=int(all(p))
            if valid:
                v=E.verdict(t,f)
                stats['both',min(2,both),v]+=1
            go(t,f,ms+(m,),both,valid)
    go(start,bis.early(start,[True]*start.n),(),0,True)
    assert n==len(out)
    stats['runs']+=n
    stats['cuts']+=1
    stats['max late > 32']+=max(b for a,b in out.values())>32
    stats['max late > max early']+=max(b for a,b in out.values())>max(a for a,b in out.values())


if __name__=='__main__':
    stats=Counter()
    for cut in k.small_cuts():
        check(F.frm(h.encode(*cut)),stats)
    print(stats)
