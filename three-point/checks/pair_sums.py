#!/usr/bin/env python3
"""Second check of the three examples, by the definition of a Sidon set.

A global Sidon set restricts to a Sidon set on each block. Retain the
largest compatible selections for each intersection with future blocks,
then test the resulting witness globally. This proves both bounds even if
independently chosen blocks could introduce new equal sums. The only
imported data are the four original coordinate sets.
"""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import runpy

data = runpy.run_path(str(Path(__file__).with_name("examples.py")))
S, T1, T2, T3 = (data[k] for k in ("S", "T1", "T2", "T3"))


def sidon(points):
    sums = {x + y for x, y in combinations_with_replacement(points, 2)}
    return len(sums) == len(points) * (len(points) + 1) // 2


def maximize(blocks):
    # A key remembers every decision that can affect a later block.
    best = {frozenset(): frozenset()}
    past = set()
    for i, block in enumerate(blocks):
        shared = past & block
        future = set().union(*blocks[i + 1:])
        new = {}
        for size in range(len(block) + 1):
            for points in combinations(sorted(block), size):
                if not sidon(points):
                    continue
                candidate = frozenset(points)
                # The key may also remember past points present further
                # ahead than this block. Retain those decisions too.
                for used, prior in best.items():
                    if used & shared != candidate & shared:
                        continue
                    union = prior | candidate
                    key = union & future
                    if key not in new or len(new[key]) < len(union):
                        new[key] = union
        best = new
        past |= block
    witness = best[frozenset()]
    if not witness <= past or not sidon(witness):
        raise ValueError("No matching global witness. Only an upper bound follows.")
    return witness


if __name__ == "__main__":
    blocks = [{243*x for x in S}, {478*x for x in T1}]
    for n, expected in [(23, 14), (32, 19), (41, 24)]:
        if n == 32:
            blocks = [{53*x for x in b} for b in blocks]
            blocks.append({30114*x + 6206830 for x in T2})
        if n == 41:
            blocks = [{8*x for x in b} for b in blocks]
            blocks.append({195741*x + 132046544 for x in T3})
        witness = maximize(blocks)
        if len(set.union(*blocks)) != n or len(witness) != expected:
            raise ValueError(n)
        print("Order", n, "maximum", len(witness), "witness", sorted(witness))
