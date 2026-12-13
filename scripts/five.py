"""A counterexample to the unqualified E<=172 marked assertion.
Stand-alone check using three equal pieces, no census or solver needed."""
from itertools import combinations as C, product
if not __debug__:raise RuntimeError
# Actual labels defined from integer masks below, printed for easy inspection.
atom=[tuple(x for x in range(10) if e>>x&1) for e in (7,138,224,304,388,536,832)]
print('single atom',atom)
assert atom[0]==(0,1,2)
G=[tuple(10*i+a for a in h) for i in range(3) for h in atom]+[(1,11,21)]
A=set(range(30))
marks={0,2,10,12,20}
demand=[{0},{2,10},{12,20}]
neighbors={x:set().union(*(set(h) for h in G if x in h)) for x in A}
degrees={x:sum(x in h for h in G) for x in A}
assert all(len(neighbors[i])==2*degrees[i]+1 for i in A)
assert 1<=min(degrees.values()) and max(degrees.values())==3
assert all(degrees[i]<=2 for i in marks)
assert all(not q.issubset(h) for q in demand[1:] for h in G)
assert not any((set(i)|set(j))==neighbors[x]-{x} and set(i).isdisjoint(j)
               for x in A for i,j in C(G,2))
def split(S):
    seen=set()
    result=[]
    while S-seen:
        group={min(S-seen)}
        while True:
            grow=set.union(*(neighbors[x] for x in group))&S
            if group==grow:break
            group=grow
        result.append(group)
        seen|=group
    return result
assert len(split(A))==1
cuts=[]
for x in sorted(A):
    pieces=split(A-{x})
    if len(pieces)>1:cuts.append(x)
    assert all(s&marks for s in pieces)
assert cuts==[1,11,21]
def trans(H,W):return all(W.intersection(h) for h in H)
assert not any(trans(atom,set(c)) for c in C(range(10),3))
minima=[set(c) for c in C(range(10),4) if trans(atom,set(c))]
eligible=[]
for x in A:
    if degrees[x]==1:eligible.append(x)
    if degrees[x]==2:
        p,q=(set.union(*(neighbors[j] for j in h if j!=x)) for h in G if x in h)
        if p&q=={x}:eligible.append(x)
assert sorted(eligible)==[0,10,20]
assert all(not(neighbors[i]&neighbors[j]) for i,j in C(eligible,2))
print("5 low marks",sorted(marks),"demands",demand,"cuts",cuts)
count=hits=0
for choices in product(minima,repeat=3):
    W={10*i+x for i,Q in enumerate(choices) for x in Q}
    if not trans(G,W):continue
    count+=1
    if trans(demand,W):hits+=1
assert count>0 and hits==0
J=len(eligible)
F=9*(18*30+15*22+10-73*12)-2*J
E=F+45*(len(marks)-2)
assert E==165
print("minima per atom",len(minima),"products",len(minima)**3)
print("n m t J F E",30,22,12,J,F,E)
print("minima",count,"meeting all",hits)
print("PASS counterexample to unconditional 172")
