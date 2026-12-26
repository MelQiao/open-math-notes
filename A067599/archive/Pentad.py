"""Five-digit periods. Run without -O."""
from functools import lru_cache
from math import gcd

V = 99999
# Selected prime divisors of S_5(r).
TESTS = {
    2: [11, 9091], 3: [2906161], 5: [21401, 25601], 7: [71, 239, 4649],
    11: [1321, 21649], 13: [265371653], 17: [2071723], 19: [191, 59281],
    23: [19707665921], 29: [3191, 16763, 43037], 31: [311, 2791],
    37: [2028119], 41: [41, 83, 1231], 43: [173, 431], 47: [35121409],
    61: [733, 1831, 2441, 4637], 79: [317, 6163, 10271],
    131: [47161, 57641], 271: [271, 1627, 2711, 24391, 56369]
}


def factor(n):
    ans = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            ans[d] = ans.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        ans[n] = 1
    return ans


def occurs(w, z):
    s = str(z)
    return s in w*((len(s)+8)//5)


def end(w, j):
    return int(w[j:] + w[:j])


def square(x):
    return x % 40 in (1, 3, 9, 13, 27, 31, 37, 39)


def subgroup(xs, goal):
    seen = {1}
    while True:
        nxt = seen | {(x*y) % 160 for x in xs for y in seen}
        if seen == nxt:
            return goal % 160 in seen
        seen = nxt


@lru_cache(None)
def allowed(p):
    if p in (2, 5):
        return False
    if V % p == 0:
        return p not in TESTS
    d = p - 1
    for r in factor(d):
        while d % r == 0 and pow(100000, d//r, p) == 1:
            d //= r
    return all(d % r for r in TESTS)


def candidates():
    initial = {}
    for w in map(str, range(10000, 100000)):
        if "1" not in w:
            continue
        fac = factor(int(w))
        if all(occurs(w, p) for p in fac):
            initial[w] = fac
    for r, ps in TESTS.items():
        assert factor(r) == {r: 1}
        for p in ps:
            assert factor(p) == {p: 1}
            assert pow(10, 5*r, V*p) == 1
        left = [w for w in initial if all(occurs(w, p) for p in ps)]
        if r == 2:
            assert left == ["11909", "90911"]
            assert all(int(w) % 11 and not occurs(w, 111) for w in left)
            assert 11 in TESTS and (10**10-1)//V % 121 != 0
        else:
            assert not left, (r, left[:3])
    small = {p for p in range(2, 10000) if factor(p) == {p: 1} and allowed(p)}
    assert min(small) == 107
    words = []
    for w, fac in initial.items():
        possible = [end(w, j) for j in range(5)]
        possible += [p for p in small if occurs(w, p)]
        xs = {x for x in possible if square(x)}
        if not subgroup(xs, -pow(9, -1, 160)):
            continue
        if not subgroup({x for x in xs if x % 5 == 1}, pow(11111, -1, 160)):
            continue
        if fac != {int(w): 1}:
            p = min(fac)
            assert p < 107 and not w.startswith(str(p)+str(fac[p])), (w, fac)
            continue
        if w[0] != "1" and not allowed(int(w)):
            if all(int(w[:j]) not in small for j in range(1, 5)):
                continue
        if int(w[-1]) > 2*w.count("1") or not square(end(w, 4)):
            continue
        words.append(w)
    assert len(initial) == 4439 and len(words) == 80
    return words


def forms(words):
    for w in words:
        ends = [j for j in range(5) if w[j] == "1" and w[(j+1) % 5] != "0"
                and square(end(w, j))]
        count = 0
        for j in ends:
            if w[j-1] != "1":
                continue
            for t in ends:
                i = (t+1) % 5
                if i == j:
                    continue
                a, c = end(w, i), end(w, j)
                assert a != c and gcd(a*c, 10) == 1
                assert 10000 <= a <= V and 0 < c <= V
                count += 1
                yield int(w), i, j, (j-i) % 5, a, c
        assert count <= 5


def check_lte():
    for p in range(3, 100000, 2):
        if p != 5 and factor(p) == {p: 1}:
            assert pow(10, p-1, p**3) != 1


if __name__ == "__main__":
    assert __debug__
    words = candidates()
    rows = list(forms(words))
    assert len(rows) == 80
    check_lte()
    for row in rows:
        print(*row)
