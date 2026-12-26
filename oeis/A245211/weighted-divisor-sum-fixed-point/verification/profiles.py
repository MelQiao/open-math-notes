"""Necessary conditions on exponents of a fixed point with two to four primes."""

from itertools import combinations
from math import prod
from sys import stderr


def feasible(rows):
    """Strict linear inequalities with t_0=1, eliminating t_i=log_p p_i."""
    for i in range(len(rows[0]) - 1, 0, -1):
        low = [r for r in rows if r[i] > 0]
        high = [r for r in rows if r[i] < 0]
        rows = [r for r in rows if not r[i]]
        for x in low:
            for y in high:
                rows.append(tuple(x[i] * b - y[i] * a for a, b in zip(x, y)))
    return all(r[0] > 0 for r in rows)


def valuation(n):
    return (n & -n).bit_length() - 1


def keep(ex):
    D = prod(e + 1 for e in ex)
    if all(e % 2 == 0 for e in ex):
        if valuation(D + 1) != sum(valuation(e + 2) - 1 for e in ex):
            return False
    elif any(e % 4 not in (0, 1) for e in ex):
        return False
    if D < 6:
        return True  # p could be 3
    residues = {1}
    for e in ex:
        values = ((e + 1) * (e + 2) // 2, e // 2 + 1)
        residues = {i * j % 3 for i in residues for j in values}
    return (D + 1) % 3 in residues


def profiles(k, r):
    # k*(D+1)<p^(num/den) for r nonsimple exponents.
    if k < 4:
        num, den = 3, 1
    elif r == 3:
        num, den = 3, 2
    elif r >= 2:
        num, den = 8, 5
    else:
        num, den = 2, 1
    found = set()

    def search(seen, ex, rows, cap, square):
        if seen == k and 0 not in ex:
            if keep(ex):
                found.add(ex)
            return
        budget = [num] + [0] * (k - 1)
        for i in range(seen):
            budget[i] += den * (ex[i] or 2)
        for i in range(min(seen + 1, k)):
            if i == seen:
                choices = [ex[i]]
            elif ex[i] == 0:
                choices = (
                    e
                    for e in range(2, cap // den - 1)
                    if (e % 2 == 0 if square else e % 4 in (0, 1)) and e % 6 != 5
                )
            else:
                continue
            for e in choices:
                row = budget.copy()
                row[i] -= den * (1 if i == seen else e + 2)
                if not feasible(rows + [row]):
                    break
                updated = (2 if e == 1 else 3) * cap if i == seen else 2 * cap - 4 * den
                search(
                    max(seen, i + 1),
                    ex[:i] + (e,) + ex[i + 1 :],
                    rows + [row],
                    updated,
                    square,
                )

    order = [
        tuple(int(j == i + 1) - int(j == i) for j in range(k)) for i in range(k - 1)
    ]
    for rep in combinations(range(k), r):
        ex = tuple(0 if i in rep else 1 for i in range(k))
        search(0, ex, order, num, False)
        if r == k:
            search(0, ex, order, num, True)
    return sorted(found)


if __name__ == "__main__":
    for r in range(5):
        values = profiles(4, r)
        print("Repeated primes", r, "profiles", len(values), file=stderr)
        for t in values:
            print(*t)
