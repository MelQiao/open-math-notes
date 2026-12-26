# 整数商为合数时，拆开后还能保留不动点吗

固定 $m\ge2$，令 $A=a(m),\ B=m-10$，且 $10A<B\le100A$。设 $d\ge1$，
$$
 Q=(A10^{d+1}+1)/B
$$
为整数，且 $Q\ge2$。由[前缀方程](Progression.md)知 $Q$ 恰有 $d$ 位。用 $U\Vert V$ 表示将两个正整数的十进制写法顺次拼接，用 $T(u)=10^{\ell(u)}$ 表示位值。对所有这样的商，无论素性，都有
$$
 mQ=A\Vert Q\Vert 1 . \tag{1}
$$

**问题在于将等式左侧按真实素因数重新编码。** 当 $Q$ 为大于 $m$ 所有素因数的素数时，这个编码正好是右侧。以下处理合数和素因数可能交错的情况。各条有限等式和不等式均有使用原题定义的 Lean 证明。

## 1. 素因数完全分开

若 $m$ 中任意素因数都小于 $Q$ 中任意素因数，则
$$
 \boxed{a(mQ)=mQ\quad\Longleftrightarrow\quad a(Q)=10Q+1.} \tag{2}
$$
因为此时 $a(mQ)=a(m)\Vert a(Q)$，用 (1) 消去相同的开头即可。[JoinTail.lean](JoinTail.lean) 的 `append_ordered` 从两个有序的素因数列表出发，证明了完整的拼接公式。`quotient_fixed_iff` 给出 (2)。

## 2. 素因数允许交错

若仅要求 $(m,Q)=1$，在 $a(mQ)=mQ$ 时仍然有
$$
 T(a(Q))=10T(Q),\qquad
 \boxed{10^{\omega(Q)}\operatorname{rad}(Q)<100Q.} \tag{3}
$$
$\omega$ 计不同素因数个数，$\operatorname{rad}$ 为这些素数各乘一次的积。特别地，如果 $Q$ 没有平方因子，就必须为素数。因为若 $Q$ 为无平方因子的合数，则 $\omega(Q)\ge2$ 且 $\operatorname{rad}(Q)=Q$。

证明用到任意 $N\ge2$ 的恒等式
$$
 T(a(N))=\prod_{p\mid N}T(p)T(v_p(N)).
$$
右侧不受块的排序影响。对互素的 $m,Q$ 代入 (1)，可消去 $T(a(m))$，得到 (3) 中的等式。再用 $T(p)>p,\ T(v_p(Q))\ge10,\ T(Q)\le10Q$，得到严格不等式。详见 [TailWidth.lean](TailWidth.lean) 的 `tail_radical`、`squarefree_quotient`。

## 3. 一个特别大的素因数

这里**不要求 $(m,Q)=1$**。设 $Q=Kq$，$q$ 为素数且大于 $mK$ 的所有素因数。若 $a(mQ)=mQ$，则
$$
 \boxed{K\equiv1\pmod{T(q)} .} \tag{4}
$$
从右侧看真实编码的最后一个块，$mQ\equiv10q+1\bmod 10T(q)$。又由 (1) 得 $mQ\equiv10Q+1$ 模同一模数。因此 $T(q)\mid(K-1)q$。由原分子知 $(q,10)=1$，故 (4) 成立。

特别地，若 $q$ 大于 $m$ 的每个素因数且 $Q<q^2$，则 $K<q$，既保证 $q$ 也大于 $K$ 的全部素因数，又迫使 $K=1$。所以
$$
 \boxed{a(mQ)=mQ,\quad q\mid Q,\quad q>\max_{p\mid m}p,\quad q>\sqrt Q
 \quad\Longrightarrow\quad Q=q}
$$
其中 $q$ 为素数。见 [TailPrime.lean](TailPrime.lean) 的 `quotient_split` 与 `dominant_prime`。

这三条不能排除所有合数。例如 (4) 本身容许 $K$ 比 $q$ 大许多。对整条等差数列，另有[合数商对应不动点的个数上界](TailCount.md)，其中不要求互素或预先确定素因数顺序。
