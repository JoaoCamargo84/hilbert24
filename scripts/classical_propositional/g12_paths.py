"""G12 input paths. Only the two inputs supply the incidence relation.
An order consists of formula nodes and exclusions of individual terms.
"""
from collections import Counter, namedtuple
from functools import cache

Data = namedtuple('Data', 'loc adj n')


def indices(g):
    """Orient the input numbering once. Tokens 2*i and 2*i+1 are mates."""
    def positive(u):
        r,*p=g.site[u]
        f=g.seq[r]
        for j in p:
            f=f[1+j]
        return f>0
    order=[]
    for u in g.site:
        if positive(u):
            order.extend([g.mate[u],u])
    pos={u:i for i,u in enumerate(order)}
    assert len(pos)==len(g.site)
    adj=[0]*len(order)
    for edge in g.edges:
        x,y=edge
        adj[pos[x]] |= 1<<pos[y]
        adj[pos[y]] |= 1<<pos[x]
    return Data([(g.site[u][0],tuple(g.site[u][1:])) for u in order],adj,len(order)//2)


def probes(data):
    @cache
    def loc(i,b):
        if isinstance(i,int): return data.loc[2*i+b]
        tag,c,x,y=i
        if tag=='fork':
            r,p=loc(x,b)
            return (y[1]+p[1],(p[0],)+p[2:]) if r==c else (r,p)
        if tag=='base' or loc(y,b)[0]==c: return loc(x,b)
        return loc(y,b)

    def sheet(i,b):
        tag,c,x,y=i
        if tag=='base' or loc(y,b)[0]==c: return None,x
        return x,y

    @cache
    def near(i,b,j,d):
        if isinstance(i,int): return bool(data.adj[2*i+b] & (1<<(2*j+d)))
        if i[0]=='fork':
            if i[3][0]==j[3][0]: return near(i[2],b,j[2],d)
            return loc(i,b)[0]==loc(j,d)[0] and loc(i,b)[0] in [i[3][1],i[3][1]+1]
        a,x=sheet(i,b)
        g,y=sheet(j,d)
        return a==g and near(x,b,y,d)

    @cache
    def words(w):
        if not w: return tuple(range(data.n))
        prev=words(w[:-1])
        c,q,t=w[-1]
        if q=='exclude': return tuple(i for i in prev if i!=t)
        if q=='branch':
            o,y=t
            return tuple(('fork',c,i,(a,y)) for a in (None,0,1) for i in prev if all(
                r!=c or (p[0]==o if a is None else (p[0]!=o and p[1]==a))
                for r,p in [loc(i,0),loc(i,1)]))
        host=[i for i in prev if any(r==c for r,p in [loc(i,0),loc(i,1)]) and all(
            r!=c or p[0]==q for r,p in [loc(i,0),loc(i,1)])]
        return tuple([('base',c,i,None) for i in prev if all(loc(i,b)[0]!=c for b in (0,1))]+[
            ('pair',c,i,j) for i in host for j in prev if all(
                r!=c or p[0]!=q for r,p in [loc(j,0),loc(j,1)])])

    def missing(w,seq,i):
        for b in (0,1):
            r,p=loc(i,b)
            f=seq[r]
            for k,q in enumerate(p):
                if f[0]=='&' and not any(near(i,b,j,d) and loc(j,d)[1][:k+1]==p[:k]+(1-q,)
                        for j in words(w) for d in (0,1)): return True
                f=f[1+q]
        return False

    return loc,near,words,missing


def ranked(data, formulas, roots, full, limit=None, *, first_defect=False, schedules=None):
    """Enumerate complete words. The frontier contains just formula labels."""
    loc,near,words,missing=probes(data)

    def visit(w,seq,cuts,allowed):
        if limit is not None and len(words(w))>limit:
            raise OverflowError('path limit')
        bad=[i for i in words(w) if missing(w,seq,i)]
        # For a separate incidence experiment we need only one ordering
        # of forced deletions. The timing checks keep every ordering.
        if first_defect:
            assert full
            bad=bad[:1]
        for i in bad:
            yield from visit(w+((None,'exclude',i),),seq,cuts,allowed)
        if not cuts and not bad:
            yield w
        if full and bad:
            return
        ordinal = 0
        for z in cuts:
            rest=tuple(r for r in cuts if r!=z)
            a,b=seq[z][1:]
            if isinstance(a,int):
                for q in (0,1):
                    tails = None if allowed is None else [u[1:] for u in allowed if u and u[0]==ordinal]
                    ordinal += 1
                    if tails is None or tails:
                        yield from visit(w+((z,q,None),),seq,rest,tails)
            else:
                t=max(seq)+1
                new={**seq,t:('&',a[1],b[1]),t+1:('&',a[2],b[2])}
                tails = None if allowed is None else [u[1:] for u in allowed if u and u[0]==ordinal]
                ordinal += 1
                if tails is None or tails:
                    ordered = rest+(t,t+1) if tails is None else (t,t+1)+rest
                    yield from visit(w+((z,'branch',(int(a[0]=='&'),t)),),new,ordered,tails)
    return tuple(visit((),formulas,roots,schedules)),(loc,near,words)


def match(L,R,probe):
    """Bijection preserving the two sites and all binary tests."""
    loc,near,_=probe
    if L==R:
        return True
    if len(L)!=len(R):
        return False
    def label(x):
        return loc(x,0),loc(x,1)
    if Counter(map(label,L))!=Counter(map(label,R)):
        return False
    images={x:[y for y in R if label(y)==label(x)] for x in L}
    def search(rest,assigned):
        if not rest:
            return True
        x=rest[0]
        for y in images[x]:
            if y in assigned.values():
                continue
            if all(near(x,b,i,d)==near(y,b,j,d) for i,j in assigned.items()
                   for b in (0,1) for d in (0,1)):
                if search(rest[1:],{**assigned,x:y}):
                    return True
        return False
    return search(sorted(L,key=lambda i:len(images[i])),{})


def timing(g,cuts,limit=None):
    data=indices(g)
    forms=dict(enumerate(g.seq))
    a,probe=ranked(data,forms,cuts,False,limit)
    e,_=ranked(data,forms,cuts,True,limit)
    words=probe[2]
    good=all(w in e or any(match(words(w),words(v),probe) for v in e) for w in a)
    return good,Counter(len(words(w)) for w in a),Counter(len(words(w)) for w in e)
