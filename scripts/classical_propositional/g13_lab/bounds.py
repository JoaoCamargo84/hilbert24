# Upper bounds for the number of early outcomes and lower bounds for the dead hosts.
from functools import lru_cache
from math import factorial
@lru_cache(None)
def E(L,K):   # L uncut leaves, K unopened connectives, pending roots L-K; maximum over the number c of pending compounds
    if L==0: return 1
    r=L-K; best=0
    for c in range(1 if K else 0, min(r,K)+1):
        t=(c*E(L,K-1) if c else 0)+(2*(r-c)*E(L-1,K) if r-c else 0)
        best=max(best,t)
    return best
# exact maximum over formulas: 2^n (2n-1)!/prod of subtree sizes
@lru_cache(None)
def minprod(n):  # minimal product of node counts of subtrees
    if n==1: return 1
    return (2*n-1)*min(minprod(a)*minprod(n-a) for a in range(1,n))
def m(k,first=1):
    x=1
    for i in range(k): x=x*(1+(first if i==0 else 1)*x)
    return x
print('n   E(n,n-1)   exact max   k(no closed) m_k(1) m_k(3) m_k(9) | with q closed components')
for n in range(3,11):   # larger n overflow the float format
    ex=2**n*factorial(2*n-1)//minprod(n)
    q=(n-2)//4 if n>=6 else 0
    k=n-1
    f=lambda x: '%.3g'%x
    print(n,E(n,n-1),ex,k,f(m(k)),f(m(k,3)),f(m(k,9)) if k<9 else '-', '| q',(n-1)//4 if n>=6 else 0, 'k',n-1-((n-1)//4 if n>=6 else 0), f(m(n-1-((n-1)//4 if n>=6 else 0))), f(m(n-1-((n-1)//4 if n>=6 else 0),3)))
