#!/usr/bin/env python3
"""Generate the integer data in examples.json. Run with Python 3.10+."""
from itertools import combinations
from pathlib import Path
import json
import runpy

here = Path(__file__).parent
tools = runpy.run_path(str(here / "examples.py"))
sums = runpy.run_path(str(here / "pair_sums.py"))


def emit(label, points, witness):
    points = sorted(points)
    n = len(points)
    triples = tools["progressions"](points)
    graph = tools["check_small_deletions"](points, triples)
    cuts = [c for c in combinations(points, 3) if not tools["connected"](graph, c)]
    size = n - tools["tau"](triples)
    if not (set(witness) <= set(points) and sums["sidon"](witness)
            and len(witness) == size and cuts):
        raise ValueError(label)
    return dict(label=label, n=n, ground=points, original_progressions=triples,
                connectivity=3, minimum_vertex_cuts=cuts, largest_size=size,
                sidon=sorted(witness), minimum_cover=sorted(set(points) - set(witness)))


def generate():
    # Salavatov, Table 5, first row. See the paper for the label correspondence.
    endpoint = [0, 106, 195, 212, 229, 290, 390, 408, 454, 458, 474, 490, 500, 526]
    first = next(v for v in combinations(endpoint, 8) if sums["sidon"](v))
    yield emit("S1", endpoint, first)
    blocks = [{243*x for x in tools["S"]}, {478*x for x in tools["T1"]}]
    yield emit("W", set.union(*blocks), sums["maximize"](blocks))
    blocks = [{53*x for x in b} for b in blocks] + [{30114*x+6206830 for x in tools["T2"]}]
    yield emit("Z", set.union(*blocks), sums["maximize"](blocks))
    blocks = [{8*x for x in b} for b in blocks] + [{195741*x+132046544 for x in tools["T3"]}]
    yield emit("Y", set.union(*blocks), sums["maximize"](blocks))


if __name__ == "__main__":
    print(json.dumps(list(generate()), indent=2))
