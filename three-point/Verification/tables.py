"""Independent small-table checks for the paper and its chain examples.

The source of the templates, arithmetic data and constructions is given in
THIRD_PARTY.md. No Python result is used as a premise by any Lean declaration.
"""
from itertools import combinations,combinations_with_replacement
from math import gcd,comb
from argparse import ArgumentParser
import json

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def digits(text):
    return tuple(frozenset(map(int,r)) for r in text.split())
def covers(S, edges):
    return all(not S.isdisjoint(e) for e in edges)
def canonical(X):
    return ''.join(map(str,sorted(X))) or '-'

rows = [
    ('134 235 367 468 479 589', '345 348 349 369 378 389 456 457 1269 1278',
     ['- - - 8 9 6 7','- - 89 7 6 5 5']),
    ('134 235 367 468 569 789', '349 358 367 368 369 389 457 1267 1268 1269',
     ['- 68 - 4 9 4 7','- - 69 5 8 7 5']),
    ('183 284 856 879 357 469', '348 368 389 458 478 568 589 678 789 1259 1267',
     ['57 - 3 9 3 - 6','- 69 7 4 5 - 4'])]
def blocks():
    for index,(raw,payments,missing) in enumerate(rows,1):
        edges = digits(raw)
        interior = range(3,10)
        ends = {1,2}
        check(sum(len(e-ends) for e in edges)==16,'base incidence')
        check(all(sum(i in e for e in edges)>=2 for i in interior),'not interior')
        all3 = list(map(set,combinations(interior,3)))
        check(all(any(i in S and covers(S,edges) for S in all3) for i in interior),'prescription')
        check(any(covers(ends.union(S),edges) for S in combinations(interior,2)),'both ends')
        bad = []
        for h in (1,2):
            choices = [S for S in all3 if covers(S|{h},edges)]
            omit = [{j for j in interior if not any({i,j}<=S for S in choices)}
                    for i in interior]
            check(all(any(B <= e for e in edges) for B in omit),'obstruction')
            check(' '.join(map(canonical,omit)) == missing[h-1],'table on page 16')
            bad.append(omit)
        check(all(x.isdisjoint(y) for x,y in zip(*bad)),'at least one end')
        offers = digits(payments)
        check(all((len(S)==3 or len(S)==4 and ends<=S) and covers(S,edges)
                  for S in offers),'table on page 12')
        pairs = list(map(frozenset,combinations(range(1,10),2)))
        adj = [p for p in pairs if not any(p<=S for S in offers)]
        squares = sorted((canonical(P),canonical(Q)) for P,Q in combinations(pairs,2)
                         if P!=ends and Q!=ends and P.isdisjoint(Q)
                         and all({i,j} in adj for i in P for j in Q))
        check(squares==([('16','45'),('26','45')] if index==2 else []),'cycle')
        print('row',index,'interior adjacency',' '.join(map(canonical,(p for p in adj if p.isdisjoint(ends)))),
              'remaining opposite pairs',squares)
    print('PASS prescriptions, two contacts, selected covers, four-cycle test')

def progressions(W):
    return tuple(frozenset((i,j,k)) for i,j,k in combinations(sorted(W),3) if i+k==2*j)
def good(W):
    return all(len({j-i for i,j in combinations(T,2)})>=5 for T in combinations(sorted(W),4))
def sidon(W):
    return len({x+y for x,y in combinations_with_replacement(W,2)})==comb(len(W)+1,2)
def union(L):
    return frozenset().union(*L)

def endpoint():
    W=(0,106,195,212,229,290,390,408,454,458,474,490,500,526)
    E=set(progressions(W))
    check(good(W) and len(E)==12 and union(E)==set(W),'S1 geometry')
    check(not any(covers(set(T),E) for T in combinations(W,5)),'five-cover')
    cover = next(T for T in combinations(W,6) if covers(set(T),E))
    check(sidon(sorted(set(W)-set(cover))),'S1 complement')
    pencils = [A for A in combinations(sorted(E,key=sorted),4)
               if len(union(A))==7 and len(union(E-set(A)))==10]
    check(len(pencils)==1,'pencil count')
    A=pencils[0]
    X=union(A)&union(E-set(A))
    check(X=={106,390,458},'S1 overlap')
    print('S1, tested',comb(14,4),'four-point subsets,',comb(14,5),'five-covers,',comb(12,4),'possible pencils')
    print('six-cover',cover,'shared labels',sorted(X),'pencil',list(map(sorted,A)))
    print('PASS order-fourteen data')

O = (0,49,75,83,98,101,117,119,121,159,269)
I = O[1:-1]
def seed(n):
    indices,a,b = [
        ('014',0,49),('0124',0,49),('01234',0,49),('012458',0,101),
        ('1234689',49,75),('01234689',0,159),('012345678',0,75),
        ('0123456789',0,159),('0123456789A',0,75)][n-3]
    return tuple(O[int(i,16)] for i in indices),a,b
def U(n):
    return (5*n+11)//9
def maxima(W,required,avoid):
    S = sorted(set(W)-set(avoid))
    return next(T for k in range(len(S),-1,-1) for T in combinations(S,k)
                if sidon(T+required))
def finite_rows():
    check(good(O),'O')
    check(all((i+j)%269 for i in I for j in I),'residues')
    check(not any({0,269}<=e for e in progressions(O)),'shared inputs')
    for n in range(3,12):
        W,a,b=seed(n)
        check(0<=a<b and a in W and b in W and gcd(269,b-a)==1,'seed')
        h=len(maxima(W,(),()))
        k=len(maxima(W,(),(a,b)))
        check((h,k)==(U(n),U(n)-1),'seed bounds')
        print('seed',n,'max',h,'avoiding',k)
    for K in [(),(0,),(269,),(0,269)]:
        h=len(maxima(I,K,()))
        k=len(maxima(I,K,(101,119)))
        check(h==(5 if K else 6) and k==h-1,'layer')
        print('inputs',K,'max',h,'avoiding',k)
    print('PASS seed and layer data')

def example(n):
    check(n>14,'examples are for n>14')
    s=3+(n-3)%9
    W,a,b=seed(s)
    T=maxima(W,(),())
    for _ in range((n-s)//9):
        d=b-a
        def f(i):
            return 269*a+d*i
        check(gcd(d,269)==1 and a in W and b in W,'ports')
        old={269*v for v in W}
        cut={269*a,269*b}
        new=set(map(f,I))
        W=tuple(sorted(old|new))
        T=tuple(sorted({269*v for v in T}|set(map(f,(49,75,83,119,121)))))
        a,b=f(101),f(119)
    L=old-cut
    check(len(W)==n and len(T)==U(n) and set(T)<=set(W),'cardinality')
    check(good(W) and sidon(T),'distances and pair sums')
    E=progressions(W)
    check(L and new and L.isdisjoint(new) and len(cut)==2 and set(W)==L|cut|new,'partition')
    check(all(e.isdisjoint(new) or e.isdisjoint(L) for e in E),'fixed cut')
    return dict(n=n,ground=W,sidon=T,largest_size=U(n),cut=sorted(cut),old_side=sorted(L),
                new_side=sorted(new),original_progressions=list(map(sorted,E)))

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--example',type=int,help='print a chain example with a Sidon subset and a cut')
    n=parser.parse_args().example
    if n is None:
        blocks(); endpoint(); finite_rows()
        for i in (15,16,17,18,19,20,21,22,23,24,31,32,33):
            w=example(i)
            print('witness',i,'Sidon size',w['largest_size'],'cut',w['cut'])
        print('PASS explicit examples, maximality follows from the all-orders proof')
    else:
        print(json.dumps(example(n),ensure_ascii=False,indent=2))
