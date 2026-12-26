"""Independent prefix enumeration up to one million. Pass the output file of ReadRuns."""
from math import gcd
from pathlib import Path
import sys

from RayContent import primitive


def rows(path):
    return sorted(tuple(map(int, line.split())) for line in path.read_text().splitlines()
                  if line and line[0].isdigit())


def enumerate_prefixes(limit):
    smallest = list(range(limit + 1))
    for p in range(2, 1001):
        if smallest[p] == p:
            for v in range(p * p, limit + 1, p):
                if smallest[v] == v:
                    smallest[v] = p
    for m in range(11, limit + 1, 2):
        if m % 5 == 0:
            continue
        b, v, code = m - 10, m, ""
        while v > 1:
            p, e = smallest[v], 0
            while v % p == 0:
                v //= p
                e += 1
            code += str(p) + str(e)
        a = int(code)
        if not (10 * a < b <= 100 * a and gcd(a, b) == 1):
            continue
        z, first = 10 * a, 0
        for i in range(1, b + 1):
            z = z * 10 % b
            if z == b - 1:
                assert first == 0
                first = i
            if z == 10 * a:
                break
        assert z == 10 * a
        if first:
            assert primitive(a)
            yield m, a, p, first, i


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Use python3 ReadPrefixes.py ROWS with assertions enabled.")
    limit = 10**6
    found = list(enumerate_prefixes(limit))
    runs = rows(Path(sys.argv[1]))
    table = rows(Path(__file__).with_name("prefixes.tsv"))
    assert [v[:4] for v in found] == [v for v in table if v[0] <= limit]
    assert [(m, a, f) for m, a, _, _, f in found] == [v[:3] for v in runs]
    assert len(runs) == 25 and all(v[4] == 8 and v[8] < v[9] for v in runs)
    assert min(v[3] for v in found) == 136 and max(v[1] for v in found) < 10**5
    print(len(runs), "prefixes, maximum period", max(v[2] for v in runs),
          "maximum bound", max((v[8], v[9], v[0]) for v in runs))

