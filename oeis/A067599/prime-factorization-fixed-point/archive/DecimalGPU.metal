#include <metal_stdlib>
using namespace metal;

// ROW_SIZE is supplied by the host. Each column always has length 512.
constant uint H = ROW_SIZE;
constant uint N = 512 * H;
constant uint lanes = 2048 / H;
constant uint2 p = uint2(998244353u, 1004535809u);
constant long B = 1000000;
struct Params {
    uint count, k, c, last, k1, k2, wide;
};
inline uint2 small(uint2 x) { return min(x, x - 2 * p); }
inline uint2 normal(uint2 x) {
    x = small(x);
    return min(x, x - p);
}
// Shoup multiplication by a precomputed local twiddle.
inline uint2 times(uint2 x, uint4 w) { return x * w.xy - mulhi(x, w.zw) * p; }
// Montgomery product for the twist and untwist between dimensions.
inline uint2 twist(uint2 x, uint2 y) {
    uint2 lo = x * y;
    uint2 a = lo * (p - 2);
    return mulhi(x, y) + mulhi(a, p) + select(uint2(1), uint2(0), lo == 0);
}
inline uint2 square(uint2 x) {
    x = small(x);
    uint2 lo = x * x;
    uint2 a = lo * (p - 2);
    return mulhi(x, x) + mulhi(a, p) + select(uint2(1), uint2(0), lo == 0);
}
inline void fw(thread uint2 &a, thread uint2 &b, uint4 w) {
    uint2 u = small(a), v = times(b, w);
    a = u + v;
    b = u + 2 * p - v;
}
inline void bw(thread uint2 &a, thread uint2 &b, uint4 w) {
    uint2 u = small(a), v = small(b);
    a = u + v;
    b = times(u + 2 * p - v, w);
}
inline void forward(thread uint2 *x, constant uint4 *w, uint j) {
    uint4 r = w[j];
    fw(x[0], x[4], r);
    fw(x[1], x[5], r);
    fw(x[2], x[6], r);
    fw(x[3], x[7], r);
    fw(x[0], x[2], w[2 * j]);
    fw(x[1], x[3], w[2 * j]);
    fw(x[4], x[6], w[2 * j + 1]);
    fw(x[5], x[7], w[2 * j + 1]);
    fw(x[0], x[1], w[4 * j]);
    fw(x[2], x[3], w[4 * j + 1]);
    fw(x[4], x[5], w[4 * j + 2]);
    fw(x[6], x[7], w[4 * j + 3]);
}
inline void inverse8(thread uint2 *x, constant uint4 *w, uint j) {
    bw(x[0], x[1], w[4 * j]);
    bw(x[2], x[3], w[4 * j + 1]);
    bw(x[4], x[5], w[4 * j + 2]);
    bw(x[6], x[7], w[4 * j + 3]);
    bw(x[0], x[2], w[2 * j]);
    bw(x[1], x[3], w[2 * j]);
    bw(x[4], x[6], w[2 * j + 1]);
    bw(x[5], x[7], w[2 * j + 1]);
    uint4 r = w[j];
    bw(x[0], x[4], r);
    bw(x[1], x[5], r);
    bw(x[2], x[6], r);
    bw(x[3], x[7], r);
}
template <uint X, uint Y> inline void shuffle8(thread uint2 *x, threadgroup uint2 *s, uint j) {
    uint u = (j / X) * (8 * X) + j % X;
    uint v = (j / Y) * (8 * Y) + j % Y;
    threadgroup_barrier(mem_flags::mem_threadgroup);
#pragma clang loop unroll(full)
    for (uint i = 0; i < 8; i++)
        s[u + i * X] = x[i];
    threadgroup_barrier(mem_flags::mem_threadgroup);
#pragma clang loop unroll(full)
    for (uint i = 0; i < 8; i++)
        x[i] = s[v + i * Y];
}
inline void calc(thread uint2 *x, constant uint4 *w, threadgroup uint2 *s, uint j) {
    forward(x, w, 1);
    shuffle8<256, 32>(x, s, j);
    forward(x, w, 8 + j / 32);
    shuffle8<32, 4>(x, s, j);
    forward(x, w, 64 + j / 4);
}
inline void undo(thread uint2 *x, constant uint4 *w, threadgroup uint2 *s, uint j) {
    inverse8(x, w, 64 + j / 4);
    shuffle8<4, 32>(x, s, j);
    inverse8(x, w, 8 + j / 32);
    shuffle8<32, 256>(x, s, j);
    inverse8(x, w, 1);
}
inline long nearby(long x, long d) {
    long q = (long)((ulong(abs(x)) + ulong(d / 2)) / ulong(d));
    return x < 0 ? -q : q;
}
// For |x| <= 5.02*10^17, use ceil(2^83/B) to replace division.
inline long split(long x) {
    ulong y = ulong(abs(x)) + 500000ul;
    uint l = uint(y), h = uint(y >> 32);
    const uint a = 2251799813u, b = 2943117750u;
    ulong t = ulong(l) * a + ulong(h) * b + mulhi(l, b);
    long q = long((ulong(h) * a + (t >> 32)) >> 19);
    return x < 0 ? -q : q;
}
inline int raw(device const int4 *a, uint i, uint r) {
    return (i < r ? a[i].x : 0) + (i >= 1 && i <= r ? a[i - 1].y : 0) +
           (i >= 2 && i <= r + 1 ? a[i - 2].z : 0) + (i >= 3 ? a[i - 3].w : 0);
}
inline int read_digit(device const int4 *a, uint i, constant Params &h) {
    uint r = h.count;
    if (i >= r)
        return 0;
    int x = raw(a, i, r);
    if (i < 4 || i + 1 == r) {
        long carry = 0;
        for (int l = 3; l >= 0; --l) {
            long y = carry * B + raw(a, r - 1 + l, r);
            long q = nearby(y, h.last);
            carry = y - q * h.last;
            if (i == uint(l))
                x -= int(q);
        }
        if (i + 1 == r)
            x = int(carry);
    }
    return x;
}
kernel void columns(device const int4 *digits [[buffer(0)]], device uint2 *tmp [[buffer(1)]],
                    constant uint4 *w [[buffer(2)]], constant Params &h [[buffer(3)]],
                    uint j [[thread_index_in_threadgroup]],
                    uint group [[threadgroup_position_in_grid]]) {
    threadgroup uint2 scratch[2048];
    uint2 x[8];
    uint col = group * 4 + j % 4, row = j / 4;
#pragma clang loop unroll(full)
    for (uint t = 0; t < 8; t++) {
        uint i = (row + 64 * t) * H + col;
        int a = h.wide ? (i < h.count + 3 ? ((device const int *)digits)[i] : 0)
                       : read_digit(digits, i, h);
        x[t] = p + uint2(uint(a));
    }
    calc(x, w, scratch, j);
#pragma clang loop unroll(full)
    for (uint t = 0; t < 8; t++)
        tmp[(row / lanes * 8 + t) * 2048 + 4 * lanes * group + (row % lanes) * 4 + j % 4] = x[t];
}
kernel void rows(device uint2 *tmp [[buffer(0)]], constant uint4 *w [[buffer(1)]],
                 device const uint2 *tw [[buffer(2)]], uint j [[thread_index_in_threadgroup]],
                 uint group [[threadgroup_position_in_grid]]) {
    threadgroup uint2 scratch[2048];
    uint2 x[8];
    uint off = group * 2048 + (4 * lanes) * (j / (4 * lanes)) + (j % lanes) * 4 + (j / lanes) % 4;
#pragma clang loop unroll(full)
    for (uint t = 0; t < 8; t++) {
        uint i = off + 256 * t;
        x[t] = twist(tmp[i], tw[i]);
    }
    calc(x, w, scratch, j);
#pragma clang loop unroll(full)
    for (uint t = 0; t < 8; t++) {
#if ROW_SIZE == 1024
        // The even and odd subsequences have undergone nine layers.
        // Finish layer 10, square and invert it in the same SIMD group.
        uint2 peer = simd_shuffle_xor(x[t], 2);
        bool odd = (j & 2) != 0;
        uint2 a = odd ? peer : x[t], b = odd ? x[t] : peer;
        uint node = 512 + (j / 4) * 8 + t;
        fw(a, b, w[node]);
        a = square(a);
        b = square(b);
        bw(a, b, w[H + node]);
        x[t] = odd ? b : a;
#else
        x[t] = square(x[t]);
#endif
    }
    undo(x, w + H, scratch, j);
#pragma clang loop unroll(full)
    for (uint t = 0; t < 8; t++) {
        uint i = off + 256 * t;
        tmp[i] = twist(x[t], tw[N + i]);
    }
}
kernel void backcols(device const uint2 *tmp [[buffer(0)]], device uint2 *out [[buffer(1)]],
                     constant uint4 *w [[buffer(2)]], uint j [[thread_index_in_threadgroup]],
                     uint group [[threadgroup_position_in_grid]]) {
    threadgroup uint2 scratch[2048];
    uint2 x[8];
    uint col = group * 4 + j % 4, row = j / 4;
#pragma clang loop unroll(full)
    for (uint t = 0; t < 8; t++)
        x[t] = tmp[(row / lanes * 8 + t) * 2048 + 4 * lanes * group + (row % lanes) * 4 + j % 4];
    undo(x, w + H, scratch, j);
#pragma clang loop unroll(full)
    for (uint t = 0; t < 8; t++)
        out[(row + 64 * t) * H + col] = normal(x[t]);
}
// Centered CRT. The input bound ensures uniqueness.
inline long combine(uint2 x) {
    uint v = x.y + p.y - x.x;
    uint r = v * 669690699u - mulhi(v, 2863312213u) * p.y;
    long z = long(x.x) + long(min(r, r - p.y)) * long(p.x);
    const long M = 1002772198720536577L;
    return z > M / 2 ? z - M : z;
}
kernel void carries(device const uint2 *z [[buffer(0)]], device int4 *digits [[buffer(1)]],
                    constant Params &h [[buffer(2)]], constant uint &twice [[buffer(3)]],
                    uint i [[thread_position_in_grid]]) {
    if (i >= h.count)
        return;
    long a = combine(z[i]), b = combine(z[i + h.count]);
    long qa = split(a), qb = split(b);
    long t = ((a - B * qa) * h.k - (b - B * qb) * h.c) * twice;
    long q = split(t);
    long hi = (qa * h.k - qb * h.c) * twice + q;
    long h1 = split(hi);
    long h2 = split(h1);
    digits[i] = int4(int(t - B * q), int(hi - B * h1), int(h1 - B * h2), int(h2));
}

// Generic leading coefficient k up to 3.2e12.  With the extra three
// input words, a square has support through 2*r+4.  Fold at r.
kernel void expand(device const uint2 *z [[buffer(0)]], device int *parts [[buffer(1)]],
                   constant Params &h [[buffer(2)]], constant uint &twice [[buffer(3)]],
                   uint i [[thread_position_in_grid]]) {
    if (i >= h.count + 5)
        return;
    long a = i < h.count ? combine(z[i]) : 0, b = combine(z[i + h.count]);
    long a1 = split(a), a2 = split(a1), b1 = split(b), b2 = split(b1);
    long u0 = a - B * a1, u1 = a1 - B * a2, u2 = a2;
    long v0 = b - B * b1, v1 = b1 - B * b2, v2 = b2;
    long t0 = (u0 * h.k - v0 * h.c) * twice;
    long t1 = (u1 * h.k + u0 * h.k1 - v1 * h.c) * twice;
    long t2 = (u2 * h.k + u1 * h.k1 + u0 * h.k2 - v2 * h.c) * twice;
    long t3 = (u2 * h.k1 + u1 * h.k2) * twice;
    long t4 = u2 * h.k2 * twice;
    long q = split(t0);
    parts[i * 6] = int(t0 - B * q);
    t1 += q;
    q = split(t1);
    parts[i * 6 + 1] = int(t1 - B * q);
    t2 += q;
    q = split(t2);
    parts[i * 6 + 2] = int(t2 - B * q);
    t3 += q;
    q = split(t3);
    parts[i * 6 + 3] = int(t3 - B * q);
    t4 += q;
    q = split(t4);
    parts[i * 6 + 4] = int(t4 - B * q);
    parts[i * 6 + 5] = int(q);
}
inline int raw6(device const int *a, uint i, constant Params &h) {
    int v = 0;
#pragma clang loop unroll(full)
    for (uint j = 0; j < 6; j++)
        if (i >= j && i - j < h.count + 5)
            v += a[(i - j) * 6 + j];
    return v;
}
inline int balance(int a) { return a < 0 ? -((-a + 500000) / 1000000) : (a + 500000) / 1000000; }
kernel void normalize6(device const int *a [[buffer(0)]], device int *digits [[buffer(1)]],
                       constant Params &h [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    uint r = h.count;
    if (i >= r + 3)
        return;
    int v = i + 1 < r ? raw6(a, i, h) : 0;
    v -= balance(v) * 1000000;
    if (i > 0 && i < r)
        v += balance(raw6(a, i - 1, h));
    if (i < 11 || i + 1 >= r) {
        // The last weight k*(B/c) can occupy more than one word.
        // Divide the high tail by k and then B/c, and fold the quotient.
        long k = long(h.k) + long(h.k1) * B + long(h.k2) * B * B;
        long rk = 0, rg = 0;
        for (int j = 10; j >= 0; --j) {
            long y = rk * B + raw6(a, r - 1 + uint(j), h);
            long q = nearby(y, k);
            rk = y - q * k;
            long w = rg * B + q;
            long d = nearby(w, h.last);
            rg = w - d * h.last;
            if (i == uint(j))
                v -= int(d);
        }
        if (i + 1 >= r) {
            long tail = rk + k * rg;
            for (uint j = r - 1; j < i; j++)
                tail /= B;
            v += int(tail % B);
        }
    }
    digits[i] = v;
}
