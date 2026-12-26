"""Unordered exponent profiles for a nonsquarefree fixed point with k >= 5."""

from math import prod


def v2(n):
    return (n & -n).bit_length() - 1


def eligible(t):
    D = prod(e + 1 for e in t)
    if D % 2:
        if v2(D + 1) != sum(v2(e + 2) - 1 for e in t):
            return False
    elif any(e % 4 > 1 for e in t):
        return False
    # Every base is a unit modulo 3. The two choices are F_e(1), F_e(-1).
    residues = {1}
    for e in t:
        values = ((e + 1) * (e + 2) // 2, e // 2 + 1)
        residues = {x * y % 3 for x in residues for y in values}
    if (D + 1) % 3 not in residues:
        return False
    # Count mandatory multiples of each small prime among the H_e.
    for r in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if 2 * r >= D:
            break
        forced = sum(
            all(sum((j + 1) * x**j for j in range(e + 1)) % r == 0 for x in range(1, r))
            for e in t
        )
        if (D + 1) % r**forced:
            return False
    return True


def profiles(t=(), D=1, mass=0, lower=1):
    if len(t) >= 5 and t[-1] > 1 and eligible(t):
        yield t
    e = t[-1] if t else 1
    while True:
        # Adding e multiplies all earlier base bounds by e+1.
        bound = lower * (e + 1) ** mass * (e * D) ** e
        if mass + e > 24 and bound >= 10**120:
            break
        yield from profiles(t + (e,), D * (e + 1), mass + e, bound)
        e += 1


if __name__ == "__main__":
    for row in sorted(
        profiles(), key=lambda t: (sum(t) > 24, prod(e + 1 for e in t), t)
    ):
        print(*row)
