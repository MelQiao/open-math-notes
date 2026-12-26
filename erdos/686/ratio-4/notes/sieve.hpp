// Shared integer bounds for blocks.cpp and deep.cpp.
#pragma once
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <iostream>
#include <stdexcept>

using Z = mpz_class;
using Int = __int128;
using std::max;
using std::min;
constexpr long S = 1L << 46;
static_assert(sizeof(long) == 8);

long bits(const Z& a) { return mpz_sizeinbase(a.get_mpz_t(), 2); }

// Outward-rounded binary powering. No floating-point assumptions.
Z power(Z a, long k, long shift, bool up) {
    Z d = Z(1) << shift;
    Z bias = up ? d-1 : Z(0);
    Z u = d;
    for (long mask = 1L << (bits(k)-1); mask; mask >>= 1) {
        u = (u*u+bias) >> shift;
        if (mask & k) u = (u*a+bias) >> shift;
    }
    return u;
}

Z root(long k, long shift) {
    Z d = Z(1) << shift;
    Z a = d + (2*d+k-1)/k;
    for (int i = 0; i < 40; ++i) {
        Z p = power(a << 32, k, shift+32, false);
        Z next = a - a*(p-(d << 34))/(k*p);
        if (next >= a) break;
        a = next;
    }
    if (power((a-2) << 32, k, shift+32, true) > (d << 34) ||
        power(a << 32, k, shift+32, false) < (d << 34))
        throw std::runtime_error("unverified root");
    return a;
}

// Return every integer in [-L,L] with |Sa^2+Ba+G| <= T, on each monotone half.
template<class Visit>
void scan(Int B, Int G, Int T, long L, Visit visit) {
    // For a very large partial quotient, divide the polynomial by 2^30.
    // The two rounded coefficients change each value by at most |a|+1.
    long unit = S;
    if (L >= (1L << 39)) {
        unit >>= 30;
        B /= 1L << 30;
        G /= 1L << 30;
        T = (T >> 30) + L + 2;
    }
    auto H = [&](long a) { return (Int(unit)*a+B)*a+G; };
    long j = (-B - (B > 0 ? 2*unit-1 : 0))/(2*unit);
    if (j < -L || j >= L) throw std::runtime_error("vertex outside range");
    double center = -double(B)/(2*unit);
    double delta = center*center - double(G)/unit;
    if (delta < 0 && H(j) > T && H(j+1) > T) return;
    double r = std::sqrt(max(0., delta));
    // Floating point only proposes a gap between integers. Verify it exactly.
    if (std::abs(center)+r < L-1) {
        long l = std::floor(center-r), h = std::ceil(center+r);
        if (l+1 < h && H(l)>T && H(l+1)<-T && H(h-1)<-T && H(h)>T) return;
    }
    for (long sign : {-1L, 1L}) {
        long start = sign == 1 ? j+1 : -j;
        // H(sign*i) increases for i >= start.
        long lo = start, hi = L+1;
        while (lo < hi) {
            long mid = lo + (hi-lo)/2;
            if (H(sign*mid) < -T) lo = mid+1;
            else hi = mid;
        }
        for (long i = lo; i <= L && H(sign*i) <= T; ++i) visit(sign*i);
    }
}
