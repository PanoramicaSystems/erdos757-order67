"""Finite checks for the Sidon application.  Run with Python 3.10 or later.

The first check verifies the exclusions of F7 and Q8 for arithmetic
progression systems.  It uses rational row reduction, independently of
the formal proofs of Ma--Tang's reduction and Liu's exclusion in Lean.
The second check verifies all seed and layer bounds by direct enumeration.
The eleven-point block is due to contributor 7bkzb8. The chain construction
is due to wearewell124578. See the accompanying paper for references.

These finite computations are not a checker for the formal development.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def subtract_multiple(vec, scale, row):
    return tuple(a - scale * b for a, b in zip(vec, row))


def echelon(equations):
    """Return (pivot index, normalized row) pairs in increasing pivot order."""
    rows = [tuple(map(Fraction, row)) for row in equations]
    basis = []
    for column in range(len(rows[0])):
        k = next((j for j, row in enumerate(rows) if row[column]), None)
        if k is None:
            continue
        row = rows.pop(k)
        row = tuple(x / row[column] for x in row)
        basis.append((column, row))
        rows = [subtract_multiple(v, v[column], row) for v in rows]
    return basis


def residual(i, n, basis):
    """Reduce coordinate functional e_i modulo the row space."""
    v = tuple(Fraction(j == i) for j in range(n))
    for pivot, row in basis:
        v = subtract_multiple(v, v[pivot], row)
    return v


def classify(n, triples, midpoints):
    # The end pairs of distinct progressions with a common midpoint would
    # be disjoint and have equal sums, forbidden by the four-point condition.
    if len(set(midpoints)) < len(triples):
        return "same midpoint"
    equations = []
    for edge, middle in zip(triples, midpoints):
        # For each triple {a, b, c} with middle b, impose 2x_b - x_a - x_c = 0.
        equations.append([2 if j == middle else -int(j in edge) for j in range(n)])
    basis = echelon(equations)
    coords = [residual(i, n, basis) for i in range(n)]
    if len(set(coords)) < n:
        return "equal coordinates"
    # A repeated sum cannot come from pairs sharing an index after the
    # preceding check, so it really does involve four different labels.
    seen = {}
    for i, j in combinations(range(n), 2):
        total = tuple(a + b for a, b in zip(coords[i], coords[j]))
        if total in seen:
            check({i, j}.isdisjoint(seen[total]), (i, j, seen[total]))
            return "equal pair sums"
        seen[total] = (i, j)
    raise ValueError(("unresolved midpoint assignment", triples, midpoints))


def templates():
    data = [
        ("F7", 7, "012 034 056 135 246", (189, 30, 24)),
        ("Q8", 8, "601 712 623 734 645 750", (634, 35, 60)),
    ]
    print("Template: repeated midpoint, equal coordinates, equal pair sums")
    for name, n, words, expected in data:
        triples = [tuple(map(int, word)) for word in words.split()]
        counts = Counter(classify(n, triples, m) for m in product(*triples))
        values = tuple(counts[k] for k in
                       ("same midpoint", "equal coordinates", "equal pair sums"))
        check(values == expected and sum(values) == 3**len(triples), (name, counts))
        print(name, *values)


BLOCK = (0, 49, 75, 83, 98, 101, 117, 119, 121, 159, 269)
INTERIOR = BLOCK[1:-1]
PROGRESSIONS = [frozenset((x, y, z)) for x, y, z in combinations(BLOCK, 3)
                if x + z == 2 * y]


def maxima(variable, fixed, outputs):
    """Count variable points only. Compute the maximum with and without outputs."""
    overall = avoiding = -1
    for k in range(len(variable) + 1):
        for subset in combinations(variable, k):
            selected = set(subset).union(fixed)
            if any(edge <= selected for edge in PROGRESSIONS):
                continue
            overall = k
            if selected.isdisjoint(outputs):
                avoiding = k
    return overall, avoiding


def construction():
    check(len(PROGRESSIONS) == 9, PROGRESSIONS)
    for quad in combinations(BLOCK, 4):
        check(len({y - x for x, y in combinations(quad, 2)}) >= 5, quad)
    check(not any({0, 269} <= edge for edge in PROGRESSIONS), "input pair")
    check(all(0 < i < 269 for i in INTERIOR) and len(set(INTERIOR)) == 9, INTERIOR)
    check(all((i + j) % 269 for i, j in combinations_with_replacement(INTERIOR, 2)),
          "opposite residues")
    check(gcd(269, 119 - 101) == 1, "output difference")

    seeds = (
        ("014", 0, 49),
        ("0124", 0, 49),
        ("01234", 0, 49),
        ("012458", 0, 101),
        ("1234689", 49, 75),
        ("01234689", 0, 159),
        ("012345678", 0, 75),
        ("0123456789", 0, 159),
        ("0123456789A", 0, 75),
    )
    print("Seed size: maximum, maximum avoiding both outputs")
    for size, (word, a, b) in enumerate(seeds, 3):
        seed = [BLOCK[int(index, 16)] for index in word]
        check(len(set(seed)) == len(seed) == size, word)
        check({a, b} <= set(seed) and b > a and gcd(b - a, 269) == 1, word)
        result = maxima(seed, (), (a, b))
        bound = (5 * size + 11) // 9
        check(result == (bound, bound - 1), (word, result))
        print(size, *result)
    print("Selected inputs: maximum interior count, count avoiding both outputs")
    for fixed in ((), (0,), (269,), (0, 269)):
        result = maxima(INTERIOR, fixed, (101, 119))
        check(result == ((5, 4) if fixed else (6, 5)), (fixed, result))
        print(fixed, *result)


if __name__ == "__main__":
    templates()
    construction()
    print("All finite checks passed.")
