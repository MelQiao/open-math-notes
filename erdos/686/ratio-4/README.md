# Erdős 686 · Can the ratio be 4?

**Open at the 2026-12-26 literature check.** No admissible example or proof of impossibility was obtained here. These are AI-assisted working notes. The numerical ranges below are claims from the linked work, with different levels of verification. No claim of priority or peer review is made.

[中文复盘](REVIEW.zh.md) · [Original notebook and derivations in Chinese](notes/README.md) · [Reproduction and verification record](CHECKS.md)

## The question

Let $P_k(t)=(t+1)\cdots(t+k)$. Do there exist integers

$$
k\ge 2,\quad n\ge 0,\quad m\ge n+k,\qquad P_k(m)=4P_k(n)?
$$

The blocks may touch end to end. They must have no terms in common. For example, $P_{15}(5)/P_{15}(4)=20/5=4$ cancels fourteen shared terms and is inadmissible. A single valid triple would settle this case positively. A negative answer would disprove the universal claim for all integers and its restriction to squares.

[Erdős, 1979, p. 78](https://www.renyi.hu/~p_erdos/1979-23.pdf#page=8) asked about every integer greater than one. The [Erdős Problems dataset](https://github.com/teorth/erdosproblems/blob/73d784cdcf6437a9f6964dbc903fcf424934d425/data/problems.yaml#L13012-L13028) records that parent question as open. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/686.lean#L55-L64) lists the exact case `Erdos686.erdos_686.variants.four` as `research open`. The nearby `four_three` fixes $k=3$. [Yi Yu's preprint](https://aixiv.online/abs/2612.01971) explicitly mentions the open case of 4. These sources document the status we found. They cannot rule out an unindexed solution.

## What to take from the work

Write $X=n+(k+1)/2$, $Y=m+(k+1)/2$. Centering cancels the first-order asymmetry in the product. A solution forces $Y/X$ close to $4^{1/k}$ with a constrained error. [The search](notes/README.md#怎样复算) uses integer enclosures and continued fractions to sieve candidate pairs, including pairs with a large common divisor. The hard part is proving where a search can stop.

| Scope | Reported exclusion | What supplies the cutoff |
| --- | --- | --- |
| All $k\ge2$ | $n<2^{86}$ | A [position bound](notes/projection.md) limits $k$ to 138,694,916 in this range. Several finite searches cover the rest. |
| Even $2\le k\le131072$ | All $n$ for each of these lengths | The [polynomial part of a square root](notes/even.md) gives a per-length upper bound. [The sweep](notes/wide.md) still has a last length. |
| Odd $7\le k\le63$ | $X\le2^{67108864}$ | [Center divisibility](notes/odd.md) and [continued fractions](notes/deep.md). A separate [two-point argument](notes/pairs.md) would leave at most one pair per length above this range. |
| $k=7$ | $X\le2^{268435456}$ | [A longer prefix](notes/deep.md#4-单独延长长度-7-的检查) for $4^{1/7}$ using the common divisor of the centers. |

The table combines mathematical arguments and historical computations. Only selected auxiliary implications have Lean proofs. The scripts do not check all the mathematics. See [the verification record](CHECKS.md) before relying on a row.

## Where the arguments stop

**A quick counterexample to a shortcut.** The [gap divisibility condition](notes/gap.md) holds at $(k,n,m)=(2,0,2)$ since its two sides are 2 and 6, with $2\mid6$. The actual product ratio is $12/2=6$. This rules out using the divisibility test alone as a characterization. It says nothing against using it as a necessary filter.

**One point can survive.** A two-point interpolation argument reaches a contradiction by comparing two putative solutions at the same length. It has no second input when just one point exists. The [length-seven draft](notes/height7.md) instead reduces $(Y^2-4)/(X^2-4)$ to $p/q$ and obtains a necessary condition for that single point,

$$
q>2^{383391896},\qquad 0<16^{1/7}-p/q<q^{-2.79936}.
$$

The number in this inequality differs from the one used for the long prefix. An unusually large partial quotient is still logically possible. A useful next target would be an effective lower bound contradicting the displayed inequality throughout this range, or an arithmetic obstruction to lifting such a fraction to the two centers.

**Some changes of method have narrow limits.** [Julsgaard, §10](https://aixiv.online/pdf/2612.03214#page=23) studies a related least-common-multiple problem and gives the $14/5$ ceiling in the rational-function approach. The [contact draft](notes/contact.md) studies which fixed rational functions exceed $2.1$ for this curve, measuring the exponent by local order and map degree. The [common-denominator draft](notes/common.md) treats two powers on the sign quotient. Both require review. Neither rules out more general constructions. The [grid identities](notes/gridloc.md) give a separate warning. Three displayed constraints are algebraically dependent, and the leading growth rates can agree.

**A finite set can be nonempty.** Large shared prime powers match positions in the two blocks. [Gap bounds](notes/gap.md) force rapid growth with $k$. [The global drafts](notes/finite.md) try to use many translated copies of the same common factor to contradict that growth. [The proposed uniform bound](notes/gcd.md) depends on unreviewed adaptations of outside results. Even if correct, it leaves an impractical finite range. Treat this part as an argument to audit, not an input to a proof.

## Credit and scope

The original notebook [lists previous work and the limits of the comparisons](notes/README.md#与已有工作的关系), including the [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/blob/2b28b71b5a467461081e3d689659fc53df419730/reductions/Erdos686.erdos_686.variants.four.R3.lean), [earlier computations](https://github.com/hyun-J-O/erdos-problems/tree/main/erdos-686) and specific propositions of Julsgaard used for $k=5$. Equality of least common multiples and a fixed product ratio are different hypotheses. Check the statement of each imported result.

The project used OpenAI Codex extensively for mathematical exploration, writing, implementation and checking. The notes retain intermediate claims and older bounds so that arguments can be traced. When citing a claim, link to its exact file and revision and specify which assumptions and computations you checked.
