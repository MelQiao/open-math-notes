# Is 21 the only positive fixed point of OEIS A245211?

[中文复盘](复盘.md) · [Detailed mathematics in Chinese](README.md) · [Lean audit](Audit.lean)

**Status on 26 December 2026.** We found neither a proof nor a counterexample to the unrestricted conjecture. [Jaroslav Krizek's 2014 OEIS entry](https://oeis.org/A245211) asks the question explicitly. The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/245211.lean) still carries the tag `research open`, and [Left to Solve](https://lefttosolve.com/p/OeisA245211.conjecture) lists the problem as open. This is a report of a public search, which could miss a recent or unpublished solution.

OpenAI Codex was used for literature searches, mathematical arguments, implementation, testing and writing. The notes make no claim of priority or peer review. In particular the handwritten-style arguments below are drafts for scrutiny.

## The question and the gap

Let $\tau(d)$ count the positive divisors of $d$. Is the following equivalence true for every positive integer $n$?

$$
\sum_{d\mid n,\ d<n} d\,\tau(d)=n \quad\Longleftrightarrow\quad n=21.
$$

At 21 the three contributions are 1, 6 and 14. For the converse, write $n=\prod_i p_i^{e_i}$, $k=\omega(n)$, $S=\Omega(n)=\sum_i e_i$ and $D=\tau(n)=\prod_i(e_i+1)$. Adding back $nD$ turns the equation into

$$
\prod_i H_{e_i}(p_i)=(D+1)n,\qquad H_e(x)=\sum_{j=0}^e(j+1)x^j .
$$

After division by $n$ the leading terms already multiply to $D$. We only have a difference of one to account for. The size of that difference bounds the possible primes. Its integrality constrains which factors can supply each other’s prime divisors.

The obstruction to finishing the argument is the **unbounded number of distinct primes**. Effective bounds for a fixed $k$ can grow with $k$. Even the squarefree reduction below leaves infinitely many possible counts outside the cases we handled.

## What the evidence covers

| Scope | Result recorded here | Evidence and limits |
|---|---|---|
| General fixed points | For $B=k(D+1)$ and $W=\prod_i\min(e_i+1,6)$ we have $Bn\le B^W$. Also $n>\prod_i (SD/(e_i+1))^{e_i}$. | [Bounds.lean](Bounds.lean) and [Mass.lean](Mass.lean) |
| Squarefree families | Exclusions include $k=13\cdot5^j,13\cdot7^j$ for $j\ge0$ and $3\cdot13^j,5\cdot29^j$ for $j\ge1$. For $k\ge3$ at least three primes $p$ in a solution must have composite $2p+1$. | [Squarefree.lean](Squarefree.lean) |
| $k\le4$, any exponents | Only 21. The four-prime stage considered 102,533 ordered exponent profiles. | [Derivation and verifier](verification/verification.md). The separate Python cross-checks in the top directory only cover the case of four primes with exactly two repeated. |
| Squarefree, $k\le404$ | Only 21. Combined with the lower bound above, another squarefree solution would exceed $2^{167128}$. | [Cycle search](cycles/README.md), including factor certification and a small direct comparison |
| $n\le10^{120}$ **or** $S\le24$ | Only 21. After using the preceding two classifications, 145 unordered exponent profiles remained. | [Residual product search](omega/README.md). There is no size cutoff for profiles with $S\le24$. |
| $n=p^a q_1\cdots q_m$, $a\ge2$, $m\ge1$, distinct primes | Draft arguments restrict the branching and the factors of $(a+1)2^m+1$. | See the reading order below. No Lean verification of these drafts. |

The Lean audit targets 14 selected theorems against [this upstream revision](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/OEIS/245211.lean). The original conjecture is only type-checked. See the [reproduction commands](README.md#四复验). The three computer-assisted classifications require the written reductions and the programs. Their original runs included a second C++ build with undefined-behavior checks. Both builds use the same algorithms. The repository includes expected outputs, without the full original execution logs.

## How the approaches fit together

**Size.** Approximate a factor $H_e(p)/p^e$ first by $e+1$, then, when useful, by a rational function with denominator $(p-1)^2$. If the product approximation with denominator $Q$ lies strictly below the target integer, the error is at least $1/Q$. Some factor has enough error to justify refining it at a controlled cost. A separate comparison of the normalized factors gives

$$
\frac1{D+1}<\sum_i\frac{e_i}{(e_i+1)p_i}<\frac1D .
$$

Weighted AM–GM gives the lower bound on $n$. For small $k$ we projected inequalities on logarithms to enumerate exponent profiles. After fixing some bases, the reduced denominator of the remaining product must divide the product of the unknown prime powers. This supplies candidates or rules them out.

**One cycle.** If all exponents are 1, each $p$ must divide some $2q+1$. A proper closed subset would already have an integral product of its factors, leaving too little room for the others. The resulting single cycle satisfies

$$
2p_{i+1}+1=c_i p_i,\qquad \prod_i c_i=2^k+1 .
$$

We factored the right side, used congruences to restrict the distances between nontrivial labels, and matched prefixes and suffixes of a cycle. One can check a proposed cycle by recovering its only possible starting value and testing the resulting bases.

**One repeated prime.** Here $p$ needs $a$ copies while each $q_i$ needs one. The simple factors form branches below $H_a(p)$. The [chain argument](chain.md) addresses the one-path case. The [forest expansion](forest.md) collects contributions from nodes with no ancestor relation. Their coefficients can have either sign, which breaks the positivity argument used on a chain. The [semiprime argument](semiprime.md) would imply $\Omega((a+1)2^m+1)\ge3$. The [first](trunk.md) and [second](trunk2.md) branching arguments restrict the initial path up to and including the first split to at most one copy of $p$. The [one-copy case](trunk1.md) gives necessary carry constraints only. A [further draft](fourfactors.md) studies $a\equiv4\pmod{12}$.

## A failed shortcut with a reproducible witness

We tried to rule out all odd cycle lengths $k\ge3$ by forcing a common factor between the product of the reconstructed integers and $k(2^k-1)(2^k+1)$. Here is a counterexample to that intermediate claim. Run this in [cycles/](cycles/) with Python 3.9 or newer.

```python
from math import gcd, prod
from audit import bases

k = 51
c = [1] * k
c[0], c[1], c[2], c[5], c[6] = 3, 3, 43691, 2004403, 2857
x = bases(c)
assert prod(c) == 2**k + 1
assert len(set(x)) == k and min(x) > 2**(k-1)
assert all(c[i]*x[i] == 2*x[(i+1)%k]+1 for i in range(k))
assert gcd(prod(x), k*(2**k-1)*(2**k+1)) == 1
assert x[2] == 7881660122604301 and x[2] % 11 == 0
```

The gcd test misses a composite base. Since $x_2$ is divisible by 11, this cycle cannot yield a counterexample to the original conjecture.

## Where work stopped

- For the proposed extension to $S\le25$ or $D\le7500$ or $n\le10^{150}$, two generators agreed on 324 profiles. We have no confirmed complete base search and repeat run for that extension. The included verifier covers the smaller bounds in the table.
- At $k=405$ we tried grouping factors by their behavior modulo 3. We have no exclusion for that count. A useful next question is whether the congruences for **the same labels** across several moduli force incompatible gap patterns for whole families of $k$.
- For a single repeated prime, the zero-copy and one-copy cases still need a general argument. Can an upper bound from the distribution of weight-two nodes contradict the lower bound on the second carry? For multiple repeated primes the same univariate carry argument does not directly apply.

## Prior work

The [single-cycle reduction](https://zenodo.org/records/22882458) and [effective finiteness for fixed support size](https://zenodo.org/records/23252037) precede these notes. Related work includes [Sugui's formalized exclusions](https://zenodo.org/records/24437886), [Yu's 2-adic obstruction](https://zenodo.org/records/24702506) and [Stone's three- and four-prime investigations](https://github.com/blakestone-x/math/tree/d8fc73dc5aca9bc4cdd215670fc6b082de7f8368/A245211). The [odd prime-power case](https://github.com/lefttosolve2/open-math-agents/pull/7273) was already covered elsewhere. See also the [modulo 5 argument](https://github.com/lefttosolve2/open-math-agents/pull/113166).

Corrections are especially helpful when they identify an omitted case, an invalid implication, a reproducibility discrepancy, or an earlier source.
