#!/usr/bin/env python3
"""Check the three examples of vertex connectivity three. Python 3, no packages."""

from functools import lru_cache
from itertools import combinations

# Records at zero-based indices 24612, 11108, 11134 of Henry Turcotte's census.
# https://github.com/hturcotte1/Erdos-757/blob/19e4584ad10efc9dcff1c781035a97eaeb098fc4/experiments/20261014-1005-census-dfs/results/realized_n12.json.gz
T1 = {0, 132, 243, 245, 264, 283, 349, 358, 433, 434, 486, 623}
T2 = {0, 159, 314, 318, 322, 341, 342, 343, 368, 414, 485, 628}
T3 = {0, 176, 340, 352, 364, 399, 402, 405, 424, 446, 552, 680}
# Rustam Salavatov, https://hexagonmath.org/pdf/2612.01492v1, Table 5, row 2.
S = {0, 146, 156, 262, 277, 278, 292, 306, 312, 335, 378, 478, 556, 956}


def check(condition, label):
    if not condition:
        raise ValueError(label)


def progressions(X):
    return tuple((a, b, c) for a, b, c in combinations(sorted(X), 3)
                 if a + c == 2 * b)


def avoiding(edges, J):
    return tuple(e for e in edges if J.isdisjoint(e))


@lru_cache(maxsize=None)
def tau(edges):
    # Every cover must use some vertex of the first triple.
    if not edges:
        return 0
    return 1 + min(tau(avoiding(edges, {v})) for v in edges[0])


def connected(graph, removed):
    unseen = set(graph) - set(removed)
    stack = [unseen.pop()]
    while stack:
        new = unseen & graph[stack.pop()]
        unseen -= new
        stack.extend(new)
    return not unseen


def check_small_deletions(X, E):
    # Delete vertices in the original shadow. Keep surviving pairs adjacent.
    graph = {x: set() for x in X}
    for e in E:
        for u, v in combinations(e, 2):
            graph[u].add(v)
            graph[v].add(u)
    for k in range(3):
        for D in combinations(sorted(X), k):
            check(connected(graph, D), ("smaller cut", D))
    return graph


def verify(A, B, C, p, q, n, h):
    X = A | B
    check(len(X) == n and A & B == set(C), "size or intersection")
    for four in combinations(sorted(X), 4):
        check(len({b - a for a, b in combinations(four, 2)}) >= 5, four)

    E, EA, EB = progressions(X), progressions(A), progressions(B)
    check(set(EA) & set(EB) == {C}, "shared progression")
    check(set(E) == set(EA) | set(EB) and len(E) == n - 2, "progressions")

    graph = check_small_deletions(X, E)
    check(not connected(graph, C), "claimed cut")

    choices = [set(J) for k in range(4) for J in combinations(C, k)]
    for edges, expected in [(EA, p), (EB, q)]:
        profile = tuple(tau(avoiding(edges, J)) for J in choices)
        check(profile == expected, ("profile", profile))
    cost = min(len(J) + a + b for J, a, b in zip(choices, p, q))
    check(cost == tau(E) == n - h, "cover number")
    print("n = %d, progressions = %d, connectivity = 3, tau = %d, h = %d"
          % (n, len(E), cost, h))
    return X


if __name__ == "__main__":
    for block in (S, T1, T2, T3):
        check_small_deletions(block, progressions(block))
    W = verify({243*x for x in S}, {478*x for x in T1},
               (0, 116154, 232308),
               (6, 5, 5, 5, 4, 4, 4, 3), (5, 4, 4, 4, 3, 3, 3, 3), 23, 14)
    Z = verify({53*x for x in W}, {30114*x + 6206830 for x in T2},
               (6206830, 10994956, 15783082),
               (9, 8, 8, 9, 7, 8, 8, 7), (5, 4, 4, 4, 4, 3, 3, 3), 32, 19)
    Y = verify({8*x for x in Z}, {195741*x + 132046544 for x in T3},
               (132046544, 166496960, 200947376),
               (13, 12, 12, 12, 11, 12, 12, 11), (5, 4, 4, 4, 4, 3, 3, 3), 41, 24)
