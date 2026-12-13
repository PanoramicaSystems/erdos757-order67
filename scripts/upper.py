"""Independent reconstruction of the 67-point chain. No theorem input."""
from itertools import combinations as C, combinations_with_replacement as Cr
from math import comb
import json
if not __debug__:raise RuntimeError('enable checks')

def aps(X):
    return [
             tuple(sorted((i,j,k),key=X.__getitem__)) for i,j,k in C(range(len(X)),3)
             if 3*sorted((X[i],X[j],X[k]))[1]==X[i]+X[j]+X[k]]
def safeMasks(X):
    blocks=[sum(1<<k for k in p) for p in aps(X)]
    return [s for s in range(1<<len(X)) if all(s&e!=e for e in blocks)]
def valid45(X):
    hist=[0]*7
    for a,b,c,d in C(sorted(X),4):
        u=len({b-a,c-a,d-a,c-b,d-b,d-c})
        assert u>=5
        hist[u]+=1
    assert sum(hist)==comb(67,4)
    return hist
def best(t,st,S):
    if st not in t or len(S)>len(t[st]): t[st]=S
def profiles(t):
    return [len(t[k]) if k in t else None for k in range(4)]
A=[0,1,2,5]
B=[0,269,49,75,83,98,101,117,119,121,159]
base=safeMasks(A)
safe=safeMasks(B)
U=(1<<B.index(101))|(1<<B.index(119))
assert all(s.bit_count()<=2+bool(s&3) for s in base)
assert all((s&~3).bit_count()+bool(s&3)<=5+bool(s&U) for s in safe)
print("safe choices",len(base),"of",2**len(A),len(safe),"of",2**len(B))
print('local APs on block',aps(B))
X=A[:]
D={}
for k in base:best(D,k&3,[i for i in range(4) if k>>i&1])
print(0,profiles(D))
x,d=0,1
for step in range(1,8):
    new={}
    start=len(X)
    for s in safe:
        if s&3 in D:
            T=D[s&3]+[start+j-2 for j in range(2,len(B)) if s>>j&1]
            best(new,(s>>B.index(101)&1)+2*(s>>B.index(119)&1),T)
    D=new
    X=[269*z for z in X]+[269*x+d*b for b in B[2:]]
    x,d=269*x+101*d,18*d
    assert x in X and x+d in X and len(set(X))==4+9*step
    print(step,profiles(D))
S=max(D.values(),key=len)
assert len(S)==38
assert len({X[u]+X[v] for u,v in Cr(S,2)})==comb(len(S)+1,2)
T=sorted(set(range(67))-set(S))
edges=aps(X)
assert len(T)==29 and all(set(T).intersection(h) for h in edges)
assert all(2*X[b]==X[a]+X[c] for a,b,c in edges)
print("67 distinct points, quadruples placed by number of distances",valid45(X))
print("APs",len(edges),"cover",len(T),"Sidon",len(S))
print("WITNESS", json.dumps(dict(points=X,sidon=S,cover=T,aps=edges),separators=(',',':')))
print("PASS upper and witness")
