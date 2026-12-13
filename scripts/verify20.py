"""Independent direct audit of all 192 restored grids, outside Lean.
Only consumes the printed grids, cover columns and F7 records. No search imports.
"""
import json
import re
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
if not __debug__:
    raise RuntimeError("assertions required")
root = Path(__file__).resolve().parents[1] / "lean"
V=range(20)
def read():
    rows={}
    for k in range(24):
        p=root/("Grid20Book%d.lean"%k)
        b=p.read_bytes()
        print(p.name,sha256(b).hexdigest())
        R=re.findall(r'^def rem20_(\d+) : Grid := (\[.+\])\n'
                     r'theorem rem20_\1_checked : checked20 rem20_\1 (\[\S+\]) (\[\S*\]) := by$',
                     b.decode(),re.M)
        assert len(R)==8
        for i,g,w,u in R:
            i=int(i)
            assert i not in rows
            rows[i]=(list(map(frozenset,json.loads(g))),json.loads(w),json.loads(u))
    return rows
def complete(rows):
    assert set(rows)==set(range(192))
def pattern(z):
    assert len(z)==len(set(z))==7 and set(z)<=set(range(21))
    c,i,j,u,v,x,y=z
    return set(map(frozenset,[(c,i,j),(c,u,v),(c,x,y),(i,u,x),(j,v,y)]))
def independent_f7(h):
    # The centre and spoke triples are free. The two sides must be disjoint
    # and together use exactly the six noncentral vertices.
    for c in range(21):
        through=[f for f in h if c in f]
        for a,b,d in combinations(through,3):
            six=(a|b|d)-{c}
            assert len(six)==6
            if any(f<=six and six-f in h for f in h):
                return c
    raise AssertionError("no F7 in augmented graph")
def audit(i,record):
    g,w,u=record
    assert len(set(g))==len(g)==15 and all(len(e)==3 for e in g)
    assert all(len(e&f)<=1 for e,f in combinations(g,2))
    assert set.union(set(),*g)==set(V) and len(w)==len(V)
    incidence=[sum(1<<j for j,e in enumerate(g) if a in e) for a in V]
    assert max(x.bit_count() for x in incidence)<=3
    full=2**15-1
    for a,b,c,d,e,f,t in combinations(incidence,7):
        assert a|b|c|d|e|f|t!=full
    opt=[]
    for a,b,c,d,e,f,t,v in combinations(V,8):
        if (incidence[a]|incidence[b]|incidence[c]|incidence[d]|incidence[e]|
              incidence[f]|incidence[t]|incidence[v])==full:
            opt.append((a,b,c,d,e,f,t,v))
    assert opt
    bank=set(opt)
    for k in range(max(w).bit_length()):
        assert tuple(a for a in V if (w[a]>>k)&1) in bank
    pair=[]
    for a,b in combinations(V,2):
        p,q=incidence[a],incidence[b]
        if p.bit_count()>2 or q.bit_count()>2 or p&q:continue
        indices={j for j,S in enumerate(opt) if a in S or b in S}
        pair.append(((1<<a)|(1<<b),w[a]|w[b],indices))
    total=fail=0
    used=set()
    for (p,x,I),(q,y,J),(r,z,K) in combinations(pair,3):
        if (p&q)|(p&r)|(q&r):continue
        total+=1
        if x&y&z:continue       # Already checked that each column is in bank.
        assert not any(j in J and j in K for j in I)
        fail+=1
        extra=[frozenset([20]+[j for j in V if s>>j&1]) for s in (p,q,r)]
        h=set(g+extra)
        centre=independent_f7(h)
        good=[j for j,a in enumerate(u) if pattern(a)<=h]
        assert good
        used.update(good)
        print("failure",i,p,q,r,"independent centre",centre,"witness indices",good)
    assert used==set(range(len(u)))
    return Counter(rows=1,optima=len(opt),col=max(w).bit_length(),trios=total,
                   unserved=fail,records=len(u),exceptional_rows=bool(fail))
def main():
    rows=read()
    complete(rows)
    for operation in ["row","witness"]:
        test=rows.copy()
        try:
            if operation=="row":
                del test[34]
                complete(test)
            else:
                g,w,u=test[34]
                test[34]=(g,w,u[1:])
                audit(34,test[34])
        except AssertionError:
            print("negative control, removed one",operation,"in row 34: rejected")
        else:
            raise AssertionError("missing "+operation+" accepted")
    stats=Counter()
    for i,row in sorted(rows.items()):
        st=audit(i,row)
        stats.update(st)
        print(i,dict(st))
    print("all",dict(stats))
if __name__=="__main__":main()
