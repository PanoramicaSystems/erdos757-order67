"""One small exact check of the upper example, independent of the search code.
python3 -IB check_upper.py   (standard library, no files or network)
"""
from itertools import combinations
from collections import defaultdict, Counter
A = (1,36,40,44,71,87,98,109,138,178)
B = (1,165,254,259,329,343,357,378,399,455,517,656)
blocks = (A, tuple(19*x for x in A), tuple(361*x for x in B))
points = sorted(sum(blocks, ()))
def require(test):
    if not test: raise ValueError('failed check')
def distances(subset):
    return {abs(x-y) for x,y in combinations(subset,2)}
require(len(points) == len(set(points)) == 32)
hist = Counter(len(distances(q)) for q in combinations(points,4))
require(hist == {5:754,6:35206})
print('Distances per quadruple', dict(hist))
pairs = defaultdict(list)
block = {x:i for i,g in enumerate(blocks) for x in g}
for x,y in combinations(points,2):
    pairs[y-x].append((x,y))
repeat = Counter()
for pairs_at_d in pairs.values():
    if len(pairs_at_d) == 1: continue
    labels = {x for p in pairs_at_d for x in p}
    ids = {block[x] for x in labels}
    require(len(pairs_at_d) == 2 and len(labels) == 3 and len(ids) == 1)
    repeat[ids.pop()] += 1
require(repeat == {0:8,1:8,2:10})
print('Repeated distances by block', dict(repeat))
def maximum(points):
    for k in range(len(points),0,-1):
        valid = [q for q in combinations(points,k) if len(distances(q))==k*(k-1)//2]
        if valid: return k,len(valid),valid[0]
r = [maximum(g) for g in blocks]
for k,c,q in r: print('Block maximum', k, 'count', c, 'example', q)
require([(x,y) for x,y,_ in r] == [(6,22),(6,22),(7,53)])
chosen = sum((q for _,_,q in r),())
require(len(chosen)==19 and len(distances(chosen))==171)
print('PASS f(32) <= 19, attained by 25,652 subsets in this example')
# Once every repeated distance is inside one block, combining any three
# valid choices is safe and a valid set cannot exceed the sum of the maxima.
# This calculation makes no claim that every admissible set reaches 19.
