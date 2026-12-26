# 第一次分支以前至多能提供两份 $p$

**定理。** 设 $n=p^a q_1\cdots q_m$，$a\ge2,\ m\ge1$，各底数均为互异素数，且 $a(n)=n$。取[分支树定理](forest.md)中的任意分配，从总根 $H_a(p)$ 开始往下走，遇到第一个有至少两个子节点的节点即停。把这条路径上所有简单节点的 $d_v$ 相加，**包括停止处本身**，和至多为 2。若总根已经分支，这个和取 0。

这里 $d_v$ 是从 $2q_v+1$ 分配给 $p^a$ 的份数。定理允许分支后再出现任意多个分支，也允许系数 $T=(a+1)2^m+1$ 有任意多个素因子。[下一篇](trunk2.md)将上界继续降到 1。

## 1. 分段记号

沿用[分支树定理第 1、2 节](forest.md)的记号 $R=a+1,\ A=2^m,\ T=RA+1$ 及

$$
 b_1=1,\qquad p b_i=(R-i)A+h_i+b_{i+1},\qquad b_{a+1}=0.
$$

记 $t$ 为停止处各子节点的 $u_v$ 之和，则 $t\ge2$。要证的结论为 $a-t\le2$。反设 $a-t\ge3$，令 $q=t+1$，这里 $q$ 是下标。由于 $a\equiv0,1\pmod4$ 且 $a\ne5$，有 $a\ge8$。

总权重超过 $t$ 的反链只能由一个节点组成，这个节点位于上述路径上。由于 $h_q,\ldots,h_a$ 全不为 0，每个权重 $q,\ldots,a$ 都出现。对这些下标 $i$，把权重为 $i$ 的节点归为一组，记

$$
 L_i=2^{\#\{v:u_v=i\}},\quad
 n_i=2^{\#\{v:u_v<i\}},\quad C_i=\prod_{u_v<i}c_v,\quad N=n_q .
$$

约定 $n_{a+1}=A$。有 $n_{i+1}=L_i n_i$。至少两个末端在 $q$ 组以下，故 $N\ge4$。第 $i$ 组中由下至上各节点的系数记为 $c_{i,1},\ldots,c_{i,k_i}$，则

$$
 w_i=\frac1{C_i}\sum_{l=1}^{k_i}\frac{2^{l-1}}{\prod_{s=1}^{l}c_{i,s}},
 \qquad h_i=T n_i w_i,\qquad w_i\le\frac{L_i-1}{C_i}.
$$

于是 $C_{i+1}w_i$ 为奇整数。所有 $i\ge q$ 的进位为正。由后向前用进位等式，$b_i=n_i B_i$，其中 $B_i$ 为正奇整数，因为 $h_i/n_i$ 为奇整数，$A/n_i$ 和 $b_{i+1}/n_i$ 均为偶数。

## 2. 两类整数关系

记

$$
 P=p/T,\quad s=h_1/T,\quad r=a/R+s,\quad \varepsilon=b_2-a/R,\quad
 D_i=\frac{(R-i)A+b_{i+1}}{n_i}.
$$

有 $s\ge0$，$p=Tr+\varepsilon$，$p B_i=T w_i+D_i$，且 $D_i<a A/n_i$。最后一个界使用 $i\ge3$ 和 $|b_{i+1}|<5A/4$。

先给出三个估计。

1. $P>a/R\ge4/5$，并且 $PC_i>5$。若所有末端系数都大于 1，则 $C_i\ge9$。否则有末端 $(p-1)/2$，从而 $p>(2a+1)A$ 且 $C_i\ge3$，仍满足该界。
2. $|\varepsilon|<N/P$。反链中总权重为 1 和 2 的项只用到权重低于 $q$ 的森林。用分支树定理中的子集计数，有 $s+|h_2|/T\le N-1$。而 $P b_2=h_2/T+((a-1)A+b_3)/T$，后一个分数在 0 和 1 之间。又由 $P=s+(aA+b_2)/T$ 和 $|b_2|<RA/a$，得 $0<Pa/R<s+1$。两式相减即得。
3. $L_i\ge8$，$B_i<(4/15)L_i$。事实上
$$
 B_i<\frac{L_i-1}{P C_i}+\frac1{n_i},\qquad
 C_i B_i<\frac{n_i}{n_i-1}\frac{L_i-1}{P}.
$$
第二式使用 $B_i\ge1$。由 $n_i\ge4$ 和 $P C_i>5$ 得 $L_i>1+15/4$，且 $L_i$ 是 2 的幂。对 $i\ge q+1$ 有 $n_i\ge32$，所以还得到 $C_i B_i<(4/3)L_i$。

对 $q\le i\le a$，有

$$
 I_i=R C_{i+1}(r B_i-w_i)
     =\frac{R C_{i+1}}{T}(D_i-\varepsilon B_i)\in\mathbb Z ,
 \qquad
 J_i=R-i+R\varepsilon b_i-R b_{i+1},
$$
$$
 \frac{C_{i+1} J_i}{T}=(R-i)C_{i+1}-n_i I_i\in\mathbb Z . \tag{1}
$$

这是因为 $C_{i+1}$ 消去了 $s,w_i$ 的分母。若 $I_i=0$，则 $R\mid B_i$，只需将 $R C_{i+1}r B_i=R C_{i+1}w_i$ 模 $R$，并用 $\gcd(aC_{i+1},R)=1$。

## 3. 选一个非零的 $J_j$

若 $N\nmid a-t$，取 $j=q$。否则取 $j=q+1$。记 $l=R-j$。有 $n_j\nmid l$，因为第二种情形中 $l$ 为奇数。因此 $J_j\ne0$。

总有 $l\ge3$。只需检查 $a-t=4,\ N=4$ 这一种边界情形。此时 $t\ge4$，而权重低于 $q$ 的森林只含两个末端。权重 $2,\ldots,t$ 必须由这两个末端单取或合取获得，故只能 $t=4$。但两个末端若分别为 2 和 3，和为 5，矛盾。

由 (1) 及第 2 节的界，

$$
 \frac{A}{n_{j+2}}
 <\frac{C_{j+1}}{n_{j+2}}(1+|\varepsilon| b_j+b_{j+1})
 <\frac4{3 n_{j+1}}+\frac43\cdot\frac54 N\cdot\frac4{15}+\frac43
 <\frac45 N .
$$

其中 $n_{j+1}\ge32,\ N\ge4$。左边为 $\prod_{i=j+2}^a L_i$，含 $l-2$ 个因子，每个至少为 8。因此

$$
 L_{j+2}<\frac{4N}{5\cdot8^{l-3}},\qquad
 C_{j+2}<\frac{16N}{15\cdot8^{l-3}}. \tag{2}
$$

## 4. 进位与模 2 的幂相冲突

考察 $I_{j+1}$。因为 $b_{j+2}<(4/15)n_{j+3}\le(4/15)A$，有 $D_{j+1}<l A/n_{j+1}$。由 (2) 及 $n_{j+1}\ge8N$，得

$$
 \frac{C_{j+2}D_{j+1}}A
 <\frac{16l}{120\cdot8^{l-3}}\le\frac25 .
$$

另一方面

$$
 \frac{C_{j+2}|\varepsilon| B_{j+1}}A
 <\frac43\cdot\frac54\cdot\frac4{15}\cdot
 \frac{N L_{j+2}L_{j+1}}A\le\frac1{18}.
$$

因此 $|I_{j+1}|<1$，即 $I_{j+1}=0$。所以

$$
 B_{j+1}\ge R,\qquad
 \varepsilon B_{j+1}=D_{j+1}>0,\qquad
 L_{j+1}-1\ge C_{j+1} w_{j+1}=C_{j+1}r B_{j+1}\ge aC_{j+1}.
$$

写 $z=R\varepsilon=R b_2-a$。由于 $D_{j+1}$ 是 $L_{j+1}$ 的整数倍，且 $B_{j+1}$ 为奇数，$z B_{j+1}=R D_{j+1}$ 给出 $L_{j+1}\mid z$。令

$$
 M=\min(L_{j+1},n_{j+1}),\qquad K=\frac{C_{j+1}J_j}{T}.
$$

二者都是整数。由上式 $L_{j+1}>l C_{j+1}$，又由 (2) 得 $l C_{j+1}\le l C_{j+2}<8N\le n_{j+1}$。所以 $M>l C_{j+1}$。因为 $M$ 是 2 的幂，它整除 $z,b_{j+1},A$，由 (1) 得

$$
 K\equiv l C_{j+1}\pmod M .
$$

但是 $K\ne0$，且

$$
 K>-\frac{C_{j+1} b_{j+1}}A>-\frac{4}{3 L_{j+2}}>-1,
$$
$$
 K<C_{j+1}\left(\frac{l}{T}+\frac{\varepsilon b_j}A\right)
 <C_{j+1}\left(1+\frac{l b_j}{n_{j+1}B_{j+1}}\right)
 <l C_{j+1}.
$$

这给出 $0<K<l C_{j+1}<M$，与同余矛盾。故首次分支处及其以上的简单节点合计至多提供两份 $p$。
