"""Verify an explicit integer set and compute tau by an edge frontier DP.
This verifier knows nothing about the affine construction."""
from itertools import combinations
from math import comb
from hashlib import sha256
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError
file=Path(sys.argv[1])
print("input sha256",sha256(file.read_bytes()).hexdigest())
data=json.loads(file.read_text())
x=data['points']
assert len(x)==len(set(x))==67 and all(type(i) is int for i in x)
ix={v:k for k,v in enumerate(x)}
aps=set()
for i,j in combinations(sorted(x),2):
    last=2*j-i
    if last in ix:aps.add((ix[i],ix[j],ix[last]))
def matches(edges):
    assert len(edges)==len(aps) and set(map(tuple,edges))==aps
matches(data['aps'])
try:matches(data['aps'][1:])
except AssertionError:print('CONTROL missing AP rejected')
else:raise ValueError
S=set(data['sidon'])
T=set(data['cover'])
assert S|T==set(range(67)) and not S&T and len(S)==38
assert all(T.intersection(e) for e in aps)
sums=[x[i]+x[j] for i in S for j in S if i<=j]
assert len(set(sums))==len(sums)==741
total=0
for t in combinations(x,4):
    assert len({v-u for v in t for u in t})>=11
    total+=1
assert total==comb(67,4)
# Sweep the labels. Preserve only partial cover membership on the exposed
# points of triples still awaiting a future label.
state={frozenset():0}
peak=0
for v in range(67):
    check=[set(e) for e in aps if max(e)==v]
    future={a for e in aps if max(e)>v for a in e}
    new={}
    for P,val in state.items():
        for added in [False,True]:
            Q=P|{v} if added else P
            if all(Q&e for e in check):
                K=Q&future
                new[K]=min(new.get(K,68),val+int(added))
    assert new
    state=new
    peak=max(peak,len(state))
assert state=={frozenset():29}
print("PASS",total,"quadruples",len(aps),"APs, tau 29, Sidon size 38, peak states",peak)
