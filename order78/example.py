"""Exact upper example at 78. Standard library only. Run with Python 3.10+."""
from itertools import combinations, combinations_with_replacement
from math import comb
import json

def require(ok):
    if not ok:
        raise ValueError("witness check failed")

def sidon(xs):
    return len({a + b for a, b in combinations_with_replacement(xs, 2)}) == comb(len(xs)+1, 2)

def choices(block):
    for n in range(len(block)+1):
        for t in combinations(block, n):
            if sidon(t):
                yield t

def best(table, state, points):
    if state not in table or len(points) > len(table[state]):
        table[state] = points

# Two flags record the only points shared with the next block. Discarding
# collisions between blocks can only increase the optimum, hence the upper
# bound. A separate sum check below certifies that the bound is attained.
def example():
    xs = [0, 136, 200, 243, 272, 286]
    x, d = 0, 136
    dp = {}
    for t in choices(xs):
        best(dp, (x in t, x+d in t), t)
    block = [0, 269, 49, 75, 83, 98, 101, 117, 119, 121, 159]
    options = list(choices(block))
    for i in range(8):
        require(x in xs and x+d in xs)
        nxt = {}
        for t in options:
            inputs = (0 in t, 269 in t)
            if inputs in dp:
                old = tuple(269*a for a in dp[inputs])
                new = tuple(269*x+d*a for a in t if a not in (0,269))
                best(nxt, (101 in t, 119 in t), old+new)
        xs = [269*a for a in xs] + [269*x+d*a for a in block[2:]]
        x, d = 269*x+101*d, 18*d
        require(len(set(xs)) == 6+9*(i+1))
        dp = nxt
    selected = max(dp.values(), key=len)
    require(len(set(selected)) == len(selected) == 44)
    require(set(selected) <= set(xs) and sidon(selected))
    hist = {5:0, 6:0}
    for a,b,c,e in combinations(sorted(xs),4):
        k = len({b-a,c-a,e-a,c-b,e-b,e-c})
        require(k >= 5)
        hist[k] += 1
    require(sum(hist.values()) == comb(78,4))
    return dict(points=sorted(xs), selection=sorted(selected),
                max_size=len(selected), unordered_sums=comb(len(selected)+1,2),
                quadruples_by_distances=hist)

if __name__ == "__main__":
    print(json.dumps(example(), indent=2))
