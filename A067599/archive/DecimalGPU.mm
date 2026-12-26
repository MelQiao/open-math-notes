// Exact exponentiation for decimal binomial families, with Metal compute kernels.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <gmp.h>
using namespace std;
using U = uint32_t;
using W = uint64_t;
using Params = array<U, 7>;
#ifndef ROW_SIZE
#define ROW_SIZE 512
#endif
constexpr U H = ROW_SIZE, N = 512 * H, B = 1000000;
static_assert(H == 512 || H == 1024);
static_assert(sizeof(long) == 8 && sizeof(U) == 4);
constexpr U P[] = {998244353, 1004535809};

U mul(U a, U b, U p) { return W(a) * b % p; }
U power(U a, U b, U p) {
    U r = 1;
    while (b) {
        if (b & 1)
            r = mul(r, a, p);
        a = mul(a, a, p);
        b >>= 1;
    }
    return r;
}
U reverseBits(U x, U n) {
    U r = 0;
    for (; n > 1; n >>= 1, x >>= 1)
        r = 2 * r + x % 2;
    return r;
}
using Buffer = id<MTLBuffer>;
using Pipeline = id<MTLComputePipelineState>;
using Encoder = id<MTLComputeCommandEncoder>;

void check(bool ok, NSError *err) {
    if (ok)
        return;
    fprintf(stderr, "%s\n", err.localizedDescription.UTF8String);
    exit(2);
}
void twiddles(Buffer local, Buffer global) {
    for (int i = 0; i < 2; i++) {
        U p = P[i];
        assert((p - 1) % N == 0);
        U z = power(3, (p - 1) / N, p);
        assert(power(z, N / 2, p) == p - 1);
        vector<U> values(N);
        values[0] = 1;
        for (U j = 1; j < N; j++)
            values[j] = mul(values[j - 1], z, p);
        auto set = [&](Buffer b, U j, U a) {
            assert((4 * j + 4) * sizeof(U) <= b.length);
            auto t = (U *)b.contents + 4 * j + i;
            t[0] = a;
            t[2] = (W(a) << 32) / p;
        };
        for (U m = 1; m < H; m *= 2)
            for (U j = 0; j < m; j++) {
                U e = reverseBits(j, m) * (N / (2 * m));
                set(local, m + j, values[e]);
                set(local, H + m + j, values[(N - e) % N]);
            }
        U scale = U((W(1) << 32) / N);
        for (U a = 0; a < 512; a++)
            for (U b = 0; b < H; b++) {
                U e = reverseBits(a, 512) * b;
                // Each Metal threadgroup owns 2048 words in the intermediate matrix.
                constexpr U lanes = 2048 / H;
                U index = (a / (8 * lanes) * 8 + a % 8) * 2048 + (b / 4) * (4 * lanes) +
                          (a / 8 % lanes) * 4 + b % 4;
                assert(index < N);
                auto dst = (U *)global.contents + index * 2 + i;
                dst[0] = (W(values[e]) << 32) % p;
                dst[2 * N] = (W(mul(values[(N - e) % N], scale, p)) << 32) % p;
            }
    }
}
void readOut(mpz_t r, Buffer digits, U count, W k, bool wide, const mpz_t q) {
    vector<long> v(count + 3);
    auto p = (int *)digits.contents;
    if (wide) {
        for (U i = 0; i < count + 3; i++)
            v[i] = p[i];
    } else
        for (U i = 0; i < count; i++)
            for (U j = 0; j < 4; j++)
                v[i + j] += p[4 * i + j];
    string s(v.size() * 6, '0');
    long carry = 0;
    for (U i = 0; i < v.size(); i++) {
        long z = v[i] + carry;
        long t = (z % B + B) % B;
        carry = (z - t) / B;
        for (U j = 0; j < 6; j++) {
            s[s.size() - 1 - (i * 6 + j)] = char('0' + t % 10);
            t /= 10;
        }
    }
    assert(mpz_set_str(r, s.c_str(), 10) == 0);
    if (carry != 0) {
        mpz_t z;
        mpz_init(z);
        mpz_ui_pow_ui(z, 10, s.size());
        if (carry < 0)
            mpz_submul_ui(r, z, -carry);
        else
            mpz_addmul_ui(r, z, carry);
        mpz_clear(z);
    }
    mpz_mul_ui(r, r, k);
    mpz_mod(r, r, q);
}
struct Engine {
    id<MTLDevice> d;
    id<MTLCommandQueue> queue;
    Pipeline columns, rows, backcols, carries, expand, fold;
    Buffer local, global, temp, out;
    Buffer buffer(size_t size) {
        Buffer b = [d newBufferWithLength:size options:MTLResourceStorageModeShared];
        assert(b);
        return b;
    }
    Engine(const char *src) {
        d = MTLCreateSystemDefaultDevice();
        assert(d);
        queue = [d newCommandQueue];
        NSError *err = nil;
        NSString *code = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:src]
                                                   encoding:NSUTF8StringEncoding
                                                      error:&err];
        check(code != nil, err);
        code =
            [[NSString stringWithFormat:@"#define ROW_SIZE %u\n", H] stringByAppendingString:code];
        id<MTLLibrary> lib = [d newLibraryWithSource:code options:nil error:&err];
        check(lib != nil, err);
        auto build = [&](NSString *name) {
            auto f = [lib newFunctionWithName:name];
            assert(f);
            NSError *error = nil;
            auto l = [d newComputePipelineStateWithFunction:f error:&error];
            check(l != nil, error);
            assert(l.maxTotalThreadsPerThreadgroup >= 256);
            if (H == 1024)
                assert(l.threadExecutionWidth == 32);
            return l;
        };
        columns = build(@"columns");
        rows = build(@"rows");
        backcols = build(@"backcols");
        carries = build(@"carries");
        expand = build(@"expand");
        fold = build(@"normalize6");
        local = buffer(2 * H * 16);
        global = buffer(2 * N * 8);
        temp = buffer(8 * N);
        out = buffer(8 * N);
        twiddles(local, global);
    }
    void test(W k, U d, W b, U limit, bool verify) {
        assert(b > 0 && 37 <= k && k <= 3200000000000UL);
        bool wide = k != 37 && k != 74;
        assert(d <= 1000000);
        U D = d + 1;
        assert(100 <= D && D <= 3 * N);
        U r = (D + 5) / 6, c = power(10, 6 * r - D, P[0]);
        assert(2 * r + (wide ? 5 : 0) <= N);
        Params h = {r,   U(k % B), c, wide ? B / c : U(k * (B / c)), U((k / B) % B), U(k / B / B),
                    wide};
        Buffer parts = wide ? buffer(24 * (r + 5)) : nil;
        Buffer digits = buffer(wide ? 4 * (r + 3) : 16 * r);
        memset(digits.contents, 0, digits.length);
        ((int *)digits.contents)[(wide ? 1 : 4) * (r - 1)] = -int(B / c);

        mpz_t q, a, z, f;
        mpz_inits(q, a, z, f, nullptr);
        mpz_ui_pow_ui(q, 10, D);
        mpz_mul_ui(q, q, k);
        mpz_add_ui(q, q, 1);
        assert(mpz_divisible_ui_p(q, b));
        mpz_divexact_ui(q, q, b);
        assert(mpz_cmp_ui(q, 2) > 0 && mpz_odd_p(q));
        mpz_sub_ui(f, q, 1);
        U bits = mpz_sizeinbase(f, 2);
        U steps = limit ? min(limit, bits) : bits;
        mpz_fdiv_q_2exp(f, f, bits - steps);
        auto start = chrono::steady_clock::now();
        double gpu = 0;
        id<MTLCommandBuffer> live[4] = {nil, nil, nil, nil};
        U batch = 0;
        auto collect = [&](id<MTLCommandBuffer> task) {
            if (!task)
                return;
            [task waitUntilCompleted];
            check(task.status == MTLCommandBufferStatusCompleted, task.error);
            gpu += task.GPUEndTime - task.GPUStartTime;
        };
        for (U j = 0; j < steps;)
            @autoreleasepool {
                auto command = [queue commandBuffer];
                Encoder e = [command computeCommandEncoder];
                U end = min(steps, j + 128);
                auto run = [&](Pipeline p, Buffer u, Buffer v, Buffer t) {
                    [e setComputePipelineState:p];
                    [e setBuffer:u offset:0 atIndex:0];
                    [e setBuffer:v offset:0 atIndex:1];
                    [e setBuffer:t offset:0 atIndex:2];
                    [e dispatchThreadgroups:MTLSizeMake(N / 2048, 1, 1)
                        threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                };
                for (; j < end; j++) {
                    // The signed integer stored by the GPU is x. Its represented residue is k*x.
                    U bit = mpz_tstbit(f, steps - 1 - j) ? 2 : 1;
                    [e setBytes:h.data() length:sizeof(h) atIndex:3];
                    run(columns, digits, temp, local);
                    run(rows, temp, local, global);
                    run(backcols, temp, out, local);
                    [e setComputePipelineState:(wide ? expand : carries)];
                    [e setBuffer:out offset:0 atIndex:0];
                    [e setBuffer:(wide ? parts : digits) offset:0 atIndex:1];
                    [e setBytes:h.data() length:sizeof(h) atIndex:2];
                    [e setBytes:&bit length:sizeof(bit) atIndex:3];
                    auto groups = MTLSizeMake((r + 255 + (wide ? 5 : 0)) / 256, 1, 1);
                    [e dispatchThreadgroups:groups threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                    if (wide) {
                        [e setComputePipelineState:fold];
                        [e setBuffer:parts offset:0 atIndex:0];
                        [e setBuffer:digits offset:0 atIndex:1];
                        [e dispatchThreadgroups:groups
                            threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                    }
                }
                [e endEncoding];
                [command commit];
                U slot = batch++ % 4;
                collect(live[slot]);
                live[slot] = command;
                if (j % 131072 == 0) {
                    printf("%llu %u at %u/%u GPU %.1f wall %.1f\n", k, d, j, steps, gpu,
                           chrono::duration<double>(chrono::steady_clock::now() - start).count());
                    fflush(stdout);
                }
            }
        for (auto cmd : live)
            collect(cmd);
        double wall = chrono::duration<double>(chrono::steady_clock::now() - start).count();
        readOut(a, digits, r, k, wide, q);
        printf("%llu %u %u/%u %lu gpu %.3f wall %.3f %.2fus proj %.1fs\n", k, d, steps, bits,
               mpz_get_ui(a), gpu, wall, wall * 1e6 / steps, wall * bits / steps);
        fflush(stdout);
        if (verify) {
            mpz_set_ui(z, 2);
            mpz_powm(z, z, f, q);
            assert(mpz_cmp(a, z) == 0);
            puts("GMP verified");
            fflush(stdout);
        }
        if (steps == bits && mpz_get_ui(a) == 1) {
            puts(mpz_cmp_ui(a, 1) == 0 ? "PRP candidate" : "Retest with complete residue");
            exit(3);
        }
        mpz_clears(q, a, z, f, nullptr);
    }
};
W decimalArg(const char *p, W bound) {
    W x = 0;
    assert(*p);
    for (; *p; ++p) {
        assert('0' <= *p && *p <= '9' && x <= bound / 10);
        x = 10 * x + (*p - '0');
        assert(x <= bound);
    }
    return x;
}
// DecimalGPU kernels.metal run|check (A d B steps)+
// B is the cofactor minus ten. Zero steps requests the complete exponent.
int main(int argc, char **argv) {
    @autoreleasepool {
        if (argc < 7 || (argc - 3) % 4)
            return 2;
        bool checkFull = strcmp(argv[2], "check") == 0;
        if (!checkFull && strcmp(argv[2], "run") != 0)
            return 2;
        Engine engine(argv[1]);
        for (int i = 3; i < argc; i += 4)
            @autoreleasepool {
                engine.test(decimalArg(argv[i], 3200000000000ULL), decimalArg(argv[i + 1], 1000000),
                            decimalArg(argv[i + 2], 1000000000000000ULL),
                            decimalArg(argv[i + 3], 4000000), checkFull);
            }
    }
}
