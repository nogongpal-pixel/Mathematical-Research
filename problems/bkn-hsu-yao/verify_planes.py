#!/usr/bin/env python3
# Model ID: GPT-6 (exact ID unavailable)
"""Reproduce the table of exceptional corank-two restriction lines."""
from collections import Counter
from itertools import combinations
from math import gcd

LINE_COUNTS = (3, 4, 5, 6, 8)
# (type, rank), expected number of roots, histogram in LINE_COUNTS order
CASES = [
    (("E", 6), 72,  (1, 8, 5, 1, 0)),
    (("E", 7), 126, (0, 5, 5, 11, 0)),
    (("E", 8), 240, (0, 1, 0, 11, 16)),
    (("F", 4), 48,  (0, 1, 0, 5, 0)),
    (("G", 2), 12,  (0, 0, 0, 1, 0)),
]


def cartan(family, n):
    """The i-th row gives the simple coroot paired with the simple roots."""
    matrix = [[2 * int(i == j) - int(abs(i-j) == 1)
               for j in range(n)] for i in range(n)]
    if family == "E":
        matrix[-1][-2] = matrix[-2][-1] = 0
        matrix[-1][2] = matrix[2][-1] = -1
    elif family == "F":
        matrix[1][2] = -2
    elif family == "G":
        matrix[0][1] = -3
    else:
        raise ValueError(family)
    return matrix


def root_set(matrix):
    """Close the set of simple roots under the simple reflections."""
    n = len(matrix)
    roots = {tuple(int(i == j) for i in range(n)) for j in range(n)}
    todo = list(roots)
    while todo:
        r = todo.pop()
        for i, row in enumerate(matrix):
            v = list(r)
            v[i] -= sum(a*b for a, b in zip(r, row))
            v = tuple(v)
            if v not in roots:
                roots.add(v)
                todo.append(v)
    return roots


def histogram(n, roots):
    counts = Counter()
    for i, j in combinations(range(n), 2):
        directions = set()
        for root in roots:
            a, b = root[i], root[j]
            if a > 0 or b > 0:
                divisor = gcd(a, b)
                directions.add((a // divisor, b // divisor))
        counts[len(directions)] += 1
    return counts


def main():
    print("type roots |", *(f"{i:3d}" for i in LINE_COUNTS))
    for (family, rank), number, expected in CASES:
        roots = root_set(cartan(family, rank))
        counts = histogram(rank, roots)
        if len(roots) != number or counts != Counter(
                {k: v for k, v in zip(LINE_COUNTS, expected) if v}):
            raise ValueError((family, rank, len(roots), counts))
        print(f"{family}{rank}   {len(roots):4d} |",
              *(f"{counts[i]:3d}" for i in LINE_COUNTS))


if __name__ == "__main__":
    main()
