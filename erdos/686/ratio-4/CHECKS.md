# Verification record · 复验记录

[Overview](README.md) · [中文复盘](REVIEW.zh.md) · [Research notebook](notes/README.md)

**2026-12-26 packaging check.** The 114 files under [notes/](notes/) are a snapshot of the working directory. It contains 70 Markdown files, 16 Lean files, 18 Python scripts, 7 C++ programs and 3 C++ headers. The prose includes unreviewed mathematical arguments. A successful program exit establishes only that the program's checks passed on its inputs.

这次从待发布的副本执行了全部 18 个 Python 入口。`check.py` 只选了下面的小范围，`slopes.py` 使用本次编译运行的 `slopes.cpp` 的输出。其他 6 个 C++ 程序、历史大规模计算和 Lean 构建未在本轮重跑。原始记录中的临时测试、外部依赖、外部论文及大型日志不随这份快照发布。

## Reproduce the packaging check

Use a POSIX shell from this directory, with Python 3.11 and a C++17 compiler. The run used CPython 3.11.15, python-flint 0.9.0 and Apple Clang 17. The environment and all outputs below go to a new temporary directory. The combined standard output is saved in [replay.txt](replay.txt) for comparison.

~~~sh
set -eu
out="$(mktemp -d)"
python3.11 -m venv "$out/venv"
py="$out/venv/bin/python"
"$py" -m pip install python-flint==0.9.0
cd notes
clang++ -std=c++17 -O3 -Wall -Wextra -Werror slopes.cpp -o "$out/slopes"
"$out/slopes" > "$out/slopes.txt"
{
    echo '[check.py 2 12 128]'
    "$py" -B check.py 2 12 128
    for s in height7 seven binary contact common grid7 septic grid2 gridloc critical unitbalance scales
    do
        echo "[$s.py]"
        "$py" -B "$s.py"
    done
    echo '[slopes.cpp]'
    cat "$out/slopes.txt"
    echo '[slopes.py]'
    "$py" -B slopes.py < "$out/slopes.txt"
    for s in moving plane cusps odd
    do
        echo "[$s.py]"
        "$py" -B "$s.py"
    done
} > "$out/replay.txt"
diff -u ../replay.txt "$out/replay.txt"
~~~

All 18 Python invocations and the slope sieve exited with status 0 when the recorded outputs were collected. Some printed representatives or ordering may depend on the library version. Inspect any differences. The C++ diagnostic `88 active primes` was written to standard error.

| Check | Interpretation |
| --- | --- |
| [check.py](notes/check.py) | The 11 lengths from 2 to 12 used the computed even bounds and a 128-bit cutoff on $2X$ for odd lengths. This is a small rerun. |
| [odd.py](notes/odd.py) | The five lengths 7, 9, 11, 13 and 15 used the built-in exponent $2^{22}$. See [odd.md](notes/odd.md) for the divisor argument. |
| [height7.py](notes/height7.py), [seven.py](notes/seven.py) | Twenty small matrices and rational margins, plus finite rank checks. The proof for arbitrary orders in [height7.md](notes/height7.md) needs separate review. |
| [contact.py](notes/contact.py), [common.py](notes/common.py) | Finite parts of the approximation arguments, with 48 and 96 output rows respectively. |
| [slopes.cpp](notes/slopes.cpp), [slopes.py](notes/slopes.py) | The sieve returned 18 finite slopes. The exact checks ended with `D 31 C 53`. [The height cutoff](notes/slopes.md) is on the slope, not on the point's coordinates. |
| [grid7.py](notes/grid7.py), [septic.py](notes/septic.py), [grid2.py](notes/grid2.py), [gridloc.py](notes/gridloc.py) | Arithmetic for specified grid points, divisor relations and local factors. These computations do not list all rational points. |
| [critical.py](notes/critical.py), [binary.py](notes/binary.py), [cusps.py](notes/cusps.py) | Finite checks for the curve arguments. The binary run covered 128 odd parts through 255. The extension to arbitrary powers of two relies on the [doubling proof](notes/binary.md). |
| [unitbalance.py](notes/unitbalance.py), [scales.py](notes/scales.py), [moving.py](notes/moving.py), [plane.py](notes/plane.py) | Sample identities, local expansions and rank tests. These do not certify the proposed global bounds. |

## What remains historical

- [Search commands, ranges and checksums](notes/README.md#怎样复算), [short ranges](notes/short.md), [the length cutoff](notes/projection.md), [even lengths](notes/wide.md), [long prefixes](notes/deep.md) and [two-point matrices](notes/pairs.md) describe earlier runs. In particular the 156,817,778 continued-fraction quotients for $4^{1/7}$ were **not** regenerated for this release.
- The original [Lean instructions and audit scope](notes/README.md#lean-核验范围) use [Formal Conjectures at 9bc65da](https://github.com/google-deepmind/formal-conjectures/tree/9bc65daced6ad17f08f3fada894af359ce75c38b) with Lean 4.33.1. They record checks on 17 named results. The modules prove implications including bounds under the hypothesis of a solution. In particular `four_log_cutoff` and `four_odd_cutoff` take an external inequality as an input. Inspect the types. No module here claims to settle `variants.four`.
- [MIT's verification report](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) concerns external statements. The local [application to these curves](notes/mordell.md) and the [proposed uniform bound](notes/gcd.md) require their own mathematical review. The latter also depends on modifications to published arguments. External checks do not certify those modifications.

## Pointers for an audit

The MIT site now organizes these results by project. For the exact outside statements used in the fixed-length argument, see [MordellPlaneCurves.Statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/Statements/MordellPlaneCurves.lean) and [EffectiveMordellSharp.Special](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/03-effective-mordell-skolem-ridout/src/Statements/EffectiveMordellSharp.lean). Compare their hypotheses with the genus and smoothness arguments in [mordell.md](notes/mordell.md). The linked statements are pinned to the public source revision consulted at packaging time.

The original files are preserved byte for byte, including old links and whitespace. For a short independent check, start with the two examples in the [Chinese review](REVIEW.zh.md), the [explicit bound](notes/projection.md) and its [Lean statement](notes/Projection.lean). Audit the interval coverage separately from the arithmetic of individual candidate tests.
