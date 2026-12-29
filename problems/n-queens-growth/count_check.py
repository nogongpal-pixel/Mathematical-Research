"""Two independent exact counts for small boards. Only the Python standard library is used.

Run python3 -B count_check.py to regenerate counts.csv on stdout. The direct
method never uses the matching or the orientation factor. These finite checks
do not establish the asymptotic theorem.
"""
import csv
from itertools import combinations
import sys


def matchings(k, r):
    """Count un-oriented pairings with no repeated diagonal label."""
    def visit(left, labels):
        if not left:
            return 1
        i = left[0]
        total = 0
        for t, j in enumerate(left[1:], 1):
            new = (1 << (j-i)) | (1 << (i+j-1+r))
            if not new & labels:
                total += visit(left[1:t]+left[t+1:], labels | new)
        return total
    return visit(tuple(range(1, 2*k+1)), 0)


def by_cells(n):
    """Exact cover of rows using geometric orbits, including singleton orbits."""
    full = (1 << n) - 1
    candidates = [[] for _ in range(n)]
    for x in range(n):
        for y in range(n):
            orbit = set()
            i, j = x, y
            for _ in range(4):
                orbit.add((i, j))
                i, j = j, n-1-i
            if (x, y) != min(orbit):
                continue
            if any(i == a or j == b or abs(i-a) == abs(j-b)
                   for (i, j), (a, b) in combinations(orbit, 2)):
                continue
            # The four line families occupy disjoint ranges of bit positions.
            mask = 0
            for i, j in orbit:
                mask |= (1 << i) | (1 << (n+j))
                mask |= (1 << (2*n+i+j)) | (1 << (4*n+i-j+n-1))
            for i, _ in orbit:
                candidates[i].append(mask)

    def visit(used):
        left = full & ~used
        if not left:
            return 1
        i = (left & -left).bit_length()-1
        return sum(visit(used | mask) for mask in candidates[i] if not (used & mask))
    return visit(0)


def check():
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(('n', 'k', 'r', 'direct_a', 'matching_B', 'two_to_k_times_B'))
    for n in range(1, 30):
        k, r = divmod(n, 4)
        a = by_cells(n)
        if r > 1:
            if a:
                raise ValueError((n, a))
            writer.writerow((n, k, r, a, '', ''))
            continue
        b = matchings(k, r)
        if a != (1 << k)*b:
            raise ValueError((n, a, b))
        writer.writerow((n, k, r, a, b, (1 << k)*b))


if __name__ == '__main__':
    check()
