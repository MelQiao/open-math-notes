"""Check short periods of prefixes. Requires python-flint and Python assertions."""
from collections import Counter
from math import prod
from pathlib import Path
import re
import sys

from flint import fmpz

table = Path(__file__).with_name("CycleFactors.txt")
assert __debug__
data = {}
for line in table.read_text().splitlines():
    n, *factors = map(int, line.split())
    assert n == len(data) + 1
    data[n] = factors
assert len(data) == 199
primes = {p for row in data.values() for p in row}
assert len(primes) == 609
for p in primes:
    assert fmpz(p).is_prime() == 1, p

totals = {}
for h in range(1, 200):
    factors = [p for i in data if h % i == 0 for p in data[i]]
    assert prod(factors) == 10**h - 1
    totals[h] = prod(e + 1 for e in Counter(factors).values())
assert sum(totals.values()) == 14892707285
print("Verified 609 primes and 199 complete factorizations.")

# An independent direct verification for the sole surviving row.
assert fmpz(7).is_prime() and 7**4 == 2391 + 10
assert 740 < 2391 <= 7400
assert [(h, j) for h in range(1, 200) if pow(10, h, 2391) == 1
        for j in range(1, h+1) if (74 * pow(10, j, 2391) + 1) % 2391 == 0] == [(199, 137)]
print("Checked the row for m = 2401.")

if len(sys.argv) == 1:
    print("No search log provided. Did not check coverage of the enumeration.")
else:
    assert len(sys.argv) == 3
    records = []
    for line in Path(sys.argv[1]).read_text().splitlines():
        if line.startswith("progress "):
            continue
        pattern = (r"h=(\d+) total=(\d+) pairs=(\d+) mods=(\d+) exact=(\d+) "
                   r"roots=(\d+) hits=(\d+) CPU=[0-9.]+")
        row = list(map(int, re.fullmatch(pattern, line).groups()))
        h, total, pairs, _, exact, roots, hits = row
        assert h == len(records) + 1 and total == totals[h]
        assert pairs >= exact >= roots >= hits and hits == int(h == 199)
        records.append(row)
    assert len(records) == 199
    assert Path(sys.argv[2]).read_text().split() == ["199", "137", "2391", "74"]
    print("Counts by column:", *map(sum, zip(*records)))
    print("All expected divisor counts agree with the log. One surviving row.")

