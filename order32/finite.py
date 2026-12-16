"""Generate the order-1-to-40 comparison conditional on the cited results.
This checks the rounding and the 5-point case, without resolving order 32.
"""
from itertools import combinations
from math import comb
assert __debug__
# If three distinct progressions occur on five points, linearity requires
# at least 3*3 - 3 = 6 points, a contradiction. Two triples on five points
# must meet. The abstract check below gives the same lower bound.
triples=[set(t) for t in combinations(range(5),3)]
assert not any(all(len(x&y)<=1 for x,y in combinations(g,2)) for g in combinations(triples,3))
assert all(a & b for a,b in combinations(triples,2))
assert comb(19,2)==171
def lower(n):return (5*n+2+8)//9
def upper(n):return (5*n+3+8)//9
gaps=[n for n in range(1,41) if lower(n)<upper(n)]
assert gaps==[5,14,23,32]
print('size,support_lower,chain_upper,comparison,value_without_candidate')
for n in range(1,41):
    a,b=lower(n),upper(n)
    if n==32:status,v='current question',''
    elif n in gaps:
        status,v={5:('linearity',4),14:('known example and lower bound',8),23:('Turcotte',14)}[n]
    else:status,v='bounds agree',a
    assert v=='' or a<=v<=b
    print(n,a,b,status,v,sep=',')
