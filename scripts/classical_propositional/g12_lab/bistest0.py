import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
def direct(s,ms,bound):
    t=s; e=F.hub(s)
    for m in ms:
        if F.size(t,m)>bound: return None
        t=F.step(t,m); e=F.hub(F.step(e,m))
    return len(F.alive(t)),e.n
def leaves(t): return [t] if isinstance(t,int) else leaves(t[1])+leaves(t[2])
