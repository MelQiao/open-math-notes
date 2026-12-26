# Open math notes

AI-assisted research notes on open questions in number theory from [OEIS](https://oeis.org/) and [Erdős Problems](https://www.erdosproblems.com/). Each entry links to its Lean statement in [Google DeepMind’s Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), explains what we tried, and identifies the gap that remains.

这里记录未解数学问题的探索过程。点击题号进入研究笔记，或通过中文复盘查看局部结论、失败尝试和未完成的步骤。各题的核查日期和验证范围见原文。

## Problem index · 题目索引

| Problem | Research question | Status | 中文复盘 |
| --- | --- | --- | --- |
| [OEIS A067599](oeis/A067599/prime-factorization-fixed-point/) | Does the decimal encoding of a prime factorization have a fixed point? | Partial results | [素因数与指数拼接后能否得到原数？](oeis/A067599/prime-factorization-fixed-point/README.md#题目与已有工作) |
| [OEIS A245211](oeis/A245211/weighted-divisor-sum-fixed-point/EXPLORATION.md) | Is 21 the only positive fixed point of this weighted divisor sum? | Partial results | [加权真约数和的不动点是否只有 21？](oeis/A245211/weighted-divisor-sum-fixed-point/复盘.md) |
| [Erdős 686 · Ratio 4](erdos/686/ratio-4/) | Can two disjoint blocks of consecutive positive integers of the same length, at least two, have product ratio 4? | Partial results | [两段等长且不重叠的连续正整数，乘积之比能否为 4？](erdos/686/ratio-4/REVIEW.zh.md) |

## Sources and checks · 原题与复验

### OEIS A067599 · Decimal encoding of the prime factorization of n

Write each prime followed by its exponent, in increasing order of the primes. For example, $12=2^2\cdot3^1$ gives $2231$. The notes classify the case of exactly two distinct prime factors and explain why certain fixed lists of divisors cannot eliminate all candidates.

[OEIS A067599](https://oeis.org/A067599) · [`OeisA67599.conjecture`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/67599.lean#L71-L74) · [Lean audit](oeis/A067599/prime-factorization-fixed-point/archive/Audit.lean) · [Checks and replication](oeis/A067599/prime-factorization-fixed-point/README.md#复验范围)

### OEIS A245211 · Weighted sum over proper divisors

Each proper divisor $d$ contributes $d\,\tau(d)$, where $\tau(d)$ counts its positive divisors. The notes examine what a second fixed point would have to look like and explain why a proposed cycle test failed.

[OEIS A245211](https://oeis.org/A245211) · [`OeisA245211.conjecture`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/245211.lean#L65-L67) · [Lean audit](oeis/A245211/weighted-divisor-sum-fixed-point/Audit.lean) · [Checks and replication](oeis/A245211/weighted-divisor-sum-fixed-point/README.md#四复验)

### Erdős Problem 686 · Products of consecutive integers

The parent problem asks about every integer ratio greater than one. This entry studies ratio 4. The notes explain why overlapping blocks produce misleading examples and give reproducible checks for specific lengths.

[Erdős 686](https://www.erdosproblems.com/686) · [`Erdos686.erdos_686.variants.four`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/686.lean#L55-L64) · [Original notes](erdos/686/ratio-4/notes/README.md) · [Checks and replication](erdos/686/ratio-4/CHECKS.md)
