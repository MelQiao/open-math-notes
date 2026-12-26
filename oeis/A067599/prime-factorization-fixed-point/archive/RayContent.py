"""Check that A*10^j is never a proper power, for every j >= 0 on each listed prefix."""
from math import isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent


def is_power(n, k):
    if k == 2:
        return isqrt(n)**2 == n
    lo, hi = 1, 1 << ((n.bit_length() + k - 1) // k)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**k > n:
            hi = mid
        else:
            lo = mid
    return lo**k == n


def primitive(a):
    assert a > 0
    diff = 0
    while a % 2 == 0:
        a //= 2
        diff += 1
    while a % 5 == 0:
        a //= 5
        diff -= 1
    if a == 1:
        return abs(diff) == 1
    return not any(diff % k == 0 and is_power(a, k) for k in range(2, a.bit_length()))


def check(path, mode, count, codes):
    with path.open() as rows:
        if mode != "middle":
            next(rows)
        total = 0
        for line in rows:
            if mode == "middle":
                p, r, d, h, f = map(int, line.split())
                a = int(f"{p}1{r}2")
                m = p * r**2
            elif mode == "families":
                m, p, u, r, v, d, h = map(int, line.split())
                assert p**u * r**v == m
                a = int(f"{p}{u}{r}{v}")
            elif mode == "extra":
                m, a, p, d = map(int, line.split()[:4])
                assert 10**14 < m < 10**15 and a < 10**14
            else:
                m, a, p, d = map(int, line.split())
            assert primitive(a), (line, a)
            if mode != "middle" or f == 0:
                assert (mode == "extra" or m <= 10**14 and a < 10**13)
                assert codes.setdefault(m, a) == a
            total += 1
    assert total == count
    print(mode, total, "passed")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit("Use python3 RayContent.py [midplain] with assertions enabled.")
    codes = {}
    check(ROOT / "prefixes.tsv", "prefixes", 576, codes)
    check(ROOT / "families.tsv", "families", 389, codes)
    assert len(codes) == 913
    check(ROOT / "extra_prefixes.tsv", "extra", 35, codes)
    assert len(codes) == 948
    if len(sys.argv) == 2:
        check(Path(sys.argv[1]), "middle", 531576, codes)
        assert len(codes) == 364936
    else:
        print("Middle-square check skipped. Supply unfiltered output from MiddleSquare.cpp.")
    # CrossDigits.lean needs distinct numerators even after shifting widths.
    assert len({str(a).rstrip("0") for a in codes.values()}) == len(codes)
    print(len(codes), "distinct codes after stripping trailing zeros. Max:", max(codes.values()))

