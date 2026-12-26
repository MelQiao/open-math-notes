"""Verify the output from Prefixes.cpp against witnesses.tsv with exact arithmetic."""
import argparse
from pathlib import Path
from multiprocessing import Pool

from gmpy2 import mpz, powmod


def encode(n):
    blocks = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            blocks.append((p, e))
        p += 1
    if n > 1:
        blocks.append((n, 1))
    return int("".join(f"{p}{e}" for p, e in blocks)), blocks[-1][0]


def check_fermat(row):
    m, a, d, expected = row
    q, rem = divmod(a * mpz(10)**(d + 1) + 1, m - 10)
    assert rem == 0
    r = powmod(2, q - 1, q)
    assert r != 1 and r % (2**64) == expected, (m, d)
    return m, d


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, help="Prefixes.cpp output at the chosen prefix limit and 10^6 digits")
    parser.add_argument("--divisors-only", action="store_true", help="skip the expensive modular powers")
    parser.add_argument("--extended", action="store_true", help="include prefixes up to 10^15")
    args = parser.parse_args()
    assert encode(2592) == (2534, 3)
    root = Path(__file__).resolve().parent
    headers = (root / "prefixes.tsv").read_text().splitlines()
    prefixes = sorted(tuple(map(int, row.split())) for row in headers[1:])
    assert len(prefixes) == len({p[0] for p in prefixes}) == 576
    extra = []
    if args.extended:
        rows = (root / "extra_prefixes.tsv").read_text().splitlines()[1:]
        for row in rows:
            m, a, p, d, f, r = row.split()
            assert 10**14 < int(m) <= 10**15
            prefixes.append((int(m), int(a), int(p), int(d)))
            extra.append(f"{m}\t{d}\t{f}\t{r}")
        assert len(prefixes) == len({p[0] for p in prefixes}) == 611 and prefixes == sorted(prefixes)
    if args.output:
        actual = sorted(tuple(map(int, row.split())) for row in args.output.read_text().splitlines())
        assert actual == prefixes, "Different prefix list"
    else:
        print("Using the supplied prefix list. The prefix search was not rerun here.")
    table = (root / "witnesses.tsv").read_text().splitlines()
    table.extend(extra)
    witnesses = {}
    for row in table[1:]:
        m, d, f, r = row.split()
        key = int(m), int(d)
        assert key not in witnesses
        witnesses[key] = int(f), None if r == "-" else int(r)
    assert len(witnesses) == 7025 + len(extra)

    jobs, pending = [], []
    divisors = 0
    for m, a, p, first in prefixes:
        assert 2 <= m <= (10**15 if args.extended else 10**14) and encode(m) == (a, p)
        b = m - 10
        assert 10 * a < b <= 100 * a
        x = 10 * a
        earliest = None
        # Direct iteration, independent of the C++ segmented sieve and power table.
        for d in range(1, 1000001):
            x = x * 10 % b
            if x != b - 1:
                continue
            if earliest is None:
                earliest = d
            # The range of b gives 10^(d-1) <= q < 10^d. All q exceed p.
            assert len(str(p)) < d
            f, r = witnesses.pop((m, d))
            if f:
                assert r is None and 1 < f and len(str(f)) < d
                assert (a * pow(10, d + 1, b * f) + 1) % (b * f) == 0
                divisors += 1
            elif r is not None:
                assert 0 <= r < 2**64 and r != 1
                jobs.append((m, a, d, r))
            else:
                pending.append((d, m))
        assert earliest == first
    assert not witnesses
    assert divisors + len(jobs) + len(pending) == len(table) - 1
    assert all(d > 200000 for d, m in pending)
    print(f"Verified {len(prefixes)} prefix rows and {divisors} proper divisors.")
    print(f"{len(pending)} unresolved. Earliest by length: {min(pending, default=None)}", flush=True)
    if args.divisors_only:
        print(f"Skipped {len(jobs)} Fermat tests by request.")
        return
    with Pool(2) as pool:
        for m, d in pool.imap_unordered(check_fermat, sorted(jobs, key=lambda j: -j[2])):
            print("Fermat witness checked for prefix", m, "length", d, flush=True)
    print(f"Verified {divisors + len(jobs)} composites in total. {len(pending)} unresolved.")


if __name__ == "__main__":
    main()
