// Exact continued-fraction sieve for the ratio 4. Proof and ranges in even.md.
#include "sieve.hpp"

long limit(long k) {
    if (k > 16384) return 66;  // all starting values n < 2^64
    Z fact;
    mpz_fac_ui(fact.get_mpz_t(), k-1);
    if (k % 4 == 0) return (k/2 + 4 + 2*bits(k) + bits(fact) + 3)/4;
    // For odd k this is a finite search cutoff only.
    return k + 2 + (bits(fact)+1)/2;
}

void reject(const Z& u, const Z& v, long k) {
    Z n = (v-k-1)/2, m = (u-k-1)/2;
    for (long p : {65537L, 1000000007L, 1000000009L}) {
        long x = mpz_fdiv_ui(n.get_mpz_t(), p), y = mpz_fdiv_ui(m.get_mpz_t(), p);
        long lhs = 4, rhs = 1;
        for (long i = 1; i <= k; ++i) {
            lhs = lhs*(x+i) % p;
            rhs = rhs*(y+i) % p;
        }
        if (lhs != rhs) return;
    }
    Z lhs = 4, rhs = 1;
    for (long i = 1; i <= k; ++i) {
        lhs *= n+i;
        rhs *= m+i;
    }
    if (lhs == rhs) {
        std::cerr << "Witness " << k << ' ' << n << ' ' << m << '\n';
        throw std::runtime_error("solution");
    }
}

void check(long k, long minimum) {
    long bound = max(limit(k), minimum), shift = 2*bound+64;
    Z d = Z(1) << shift, a0 = root(k, shift), end = Z(1) << bound;
    Z c = Z(S)*(k*k-1)*(a0*a0-d*d)/(6*a0*d);
    Z high = c >> 32;
    Int scaled = (Int(high.get_ui()) << 32) + (c.get_ui() & 0xffffffffUL);
    Z start = k*k;
    if (k > 16384) start = Z(k)*k*k/16;
    long s = 1;
    while (s*s < k) ++s;
    Z q = 1, prev = 0, e = a0-d, f = d;
    long sign = 1, steps = 0, tested = 0, largest = 0;
    while (s*q < end) {
        if (e <= 0) throw std::runtime_error("continued fraction exhausted");
        Z quotient, rem;
        mpz_fdiv_qr(quotient.get_mpz_t(), rem.get_mpz_t(), f.get_mpz_t(), e.get_mpz_t());
        if (quotient < 1 || quotient >= (1L << 38)) throw std::runtime_error("large quotient");
        long A = quotient.get_si();
        largest = max(largest, A);
        Z next = q*A + prev;
        if (s*next > start) {
            Z x = (prev << 46)/q, y = (rem << 46)/e;
            Int X = x.get_si(), Y = y.get_si();
            Int V = max(k*k, bits(q) > 40 ? 1L<<40 : min(1L<<40, s*q.get_si()));
            Int err = (Int(2)*k*k*k*S + V*V-1)/(V*V);
            Int T = (A+2)*(err+32*s*s);
            Int lin = X-Y-Int(A)*S, pair = A*X + X*Y/S;
            Int C = sign*(Int(A)*scaled + scaled*(X+Y)/S);
            long first = sign == 1 ? -s : 1;
            for (long b = first; b <= (sign == 1 ? s : 2*s); ++b) {
                scan(b*lin, -b*b*pair-C, T, 2*s*(A+4), [&](long a) {
                    Z v = a*q + b*prev;
                    if (v <= start || v >= end || v < s*q || v >= s*next) return;
                    Z num = a0*v-sign*(a*e-b*f);
                    if (!mpz_divisible_2exp_p(num.get_mpz_t(),shift))
                        throw std::runtime_error("nonintegral center");
                    Z u = num >> shift;
                    if (u < v+2*k || mpz_odd_p(v.get_mpz_t()) == (k&1) ||
                        mpz_odd_p(u.get_mpz_t()) == (k&1)) return;
                    ++tested;
                    reject(u, v, k);
                });
            }
        }
        ++steps;
        prev.swap(q); q.swap(next); f.swap(e); e.swap(rem);
        sign = -sign;
    }
    std::cout << k << ' ' << bound << ' ' << steps << ' ' << largest << ' ' << tested << std::endl;
}

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) throw std::runtime_error("usage: blocks first last step [minimum_bits]");
    long first = std::stol(argv[1]), last = std::stol(argv[2]), step = std::stol(argv[3]);
    long minimum = argc == 5 ? std::stol(argv[4]) : 0;
    if (first < 3 || last >= (1L<<23) || first > last || step < 1 || step > 16384 ||
        minimum < 0 || minimum > (1L<<24))
        throw std::runtime_error("invalid range");
    for (long k = first; k <= last; k += step) check(k,minimum);
}
