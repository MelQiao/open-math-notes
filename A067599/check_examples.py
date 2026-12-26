"""Check two failed index restrictions for the families in TwoPrimes.lean."""
from math import gcd


def check_progression(a, exponent, step, denominator, start, stride, factor):
    """A factor divides the first numerator and survives every step."""
    if not (1 < factor < 10 ** (exponent - 2) and gcd(factor, denominator) == 1):
        raise ValueError("Expected a proper factor coprime to the denominator")
    if (a * pow(10, exponent + step * start, factor) + 1) % factor:
        raise ValueError("Factor misses the starting index")
    if pow(10, step * stride, factor) != 1:
        raise ValueError("Step does not preserve the residue")
    print(f"A={a}, t={start} mod {stride}, divisor={factor}")


if __name__ == "__main__":
    # 3t+2 is a multiple of k exactly when t=(k-2)/3 mod k.
    f = 13566027302382753094566121
    k = (f - 1) // 3
    if k % 3 != 2:
        raise ValueError("Unexpected residue of k")
    check_progression(37, 667, 930, 2177, (k - 2) // 3, k, f)

    # The residues 68 and 137 modulo 138 exhaust t+1 divisible by 69.
    check_progression(74, 137, 199, 2391, 68, 138, 13)
    check_progression(74, 137, 199, 2391, 137, 138, 139)
