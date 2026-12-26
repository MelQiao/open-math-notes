# 一段下标中有多少合数商可能保留不动点

沿用[拆分判据](TailWidth.md)。令 $A=a(m),\ B=m-10$，$10A<B\le100A$，$H=\operatorname{ord}_B(10)$，$L=\ell(m)$。设首个可行正位数为 $1\le r\le H$，写
$$
 d_t=r+Ht,\qquad Q_t=(A10^{d_t+1}+1)/B,\qquad N_t=m Q_t .
$$
若 $Q_t$ 是素数且大于 $m$ 的所有素因数，就有 $a(N_t)=N_t$。这里考察另一个方向。

**定理。** 对任意整数 $T\ge1$ 有
$$
 \boxed{
 \#\{T\le t<2T:\ Q_t\text{ 合数且 }a(N_t)=N_t\}\ll H L .
 } \tag{1}
$$
隐含常数是绝对常数。特别是对变化的前缀，只要 $T/(HL)\to\infty$，该区间中除比例趋于零的例外外，$a(N_t)=N_t$ 和 $Q_t$ 为素数等价。没有要求 $m,Q_t$ 互素，也未假设真实分解中 $m$ 的素因数都排在前面。

证明只用初等估计。最重要的两点是，真能保留不动点的合数商需要用到很多可以从同一循环小数中读出的素因数，而不同下标实际能共用的素因数很有限。只用平均重复量会额外损失 $O(\sqrt T)$ 项，最后还要对少量下标单独控制两两重叠。

## 1. 哪些素数必须从原数读出

为便于比较位数，本页 $\log$ 以 10 为底。令 $D=d_t+1,\ W=HT$，则 $W\le D\le 2W+1$。由 $B\mid10^H-1$ 得 $L\le H+1\le2H$，且 $A<B<10^H$。记 $\mathcal E$ 为 (1) 中的下标集合。

对任一不动点 $N$，有
$$
 N<\prod_{p\mid N}10^{\ell(p)+\ell(v_p(N))}
 \le\operatorname{rad}(N)\prod_{p\mid N}100v_p(N)
 \le\operatorname{rad}(N)\tau(N)^8 .
$$
最后用了 $100e\le(e+1)^8$。由初等的 $\tau(N)=N^{o(1)}$，故 $\log\operatorname{rad}(N)\ge(1-o(1))\log N$。这个除数界只需对任意固定 $\alpha>0$，在充分大的 $p$ 处用 $e+1\le2^e\le p^{\alpha e}$，有限个小素数各付一个常数即可。

对 $t\in\mathcal E$，记 $q$ 为 $N_t$ 的最大素因数。若 $q\nmid m$，则 $q\mid Q_t$ 且大于 $m$ 的每个素因数，[拆分判据 (4)](TailWidth.md#3-一个特别大的素因数)给出 $q\le\sqrt{Q_t}$。即使 $q\mid m$，也有 $q\le m$。令
$$
 \mathcal R_t=\{p:p\text{ 为素数},\ p\mid Q_t,\ p\nmid m,\ p<q\}.
$$
删去 $m$ 的所有素因数和可能额外的 $q$，可知对 $T$ 超过某个绝对常数，
$$
 \sum_{p\in\mathcal R_t}\log p
 \ \ge\ (1-o(1))\log N_t-\log m-\tfrac12\log Q_t
 \ \gg W. \tag{2}
$$
这里 $o(1)$ 来自 $N_t$ 的一般除数界，$\log m\le2H$，$\log Q_t\ge W-1$。对更小的 $T$，(1) 直接成立。

## 2. 每个非末尾素因数都比较短

对 $p\in\mathcal R_t$ 令 $k=\ell(p)$。我们证明
$$
 k\ll \sqrt{WL}. \tag{3}
$$
以下用[长间距证明](Clear.md)中的数字块比较，并允许最大素因数重复出现。只需考虑 $k>2L$。由于 $p<q$ 且 $a(N_t)=N_t$，可以写成
$$
 N_t=(Y10^k+p)10^x+S,\qquad 0<S<10^x,\qquad S>m.
$$
最后一式是因为 $S$ 中含有比 $p$ 还大的 $q$ 的整个数字块和指数，且 $p>m$。又 $N_t<10^{D+L}$，即 $k+x\le D+L$。由
$$
 B N_t=m A10^D+m
$$
可知 $10^{k+x}\mid b N_t-m10^L$，其中 $b=B10^L$。于是
$$
 v=(bS-m10^L)/10^x,\qquad u=(bp+v)/10^k
$$
均为正整数且不超过 $b<10^{2L}$。

令 $j$ 为最接近 $D/k$ 的整数，$\Delta=D-jk$，有 $|\Delta|\le k/2$。由 $u10^k\equiv v\bmod p$ 及 $p\mid A10^D+1$ 得
$$
 p\ \bigm|\ A v^j 10^{\max(\Delta,0)}+u^j10^{\max(-\Delta,0)}.
$$
右侧严格为正，故
$$
 k-1\le\log p\le 1+L+2Lj+k/2,\qquad j\le D/k+1/2 .
$$
这就给出 $k^2\le(4L+4)k+4LD$，从而得到 (3)。

## 3. 全部可读出的素数

十进制中 $Q_t$ 的前 $d_t-1$ 位取自同一个数 $10A/B$ 的纯循环小数，因为
$$
 Q_t-1=\left\lfloor \frac{10A}{B}\,10^{d_t}\right\rfloor,
 \qquad (Q_t,10)=1.
$$
从 $Q_t-1$ 加 1 时个位不会进位，若有需要则把 $Q_t-1$ 左补零到 $d_t$ 位。这里 $1/10<10A/B<1$，左端等号不可能，因为 $B$ 与 10 互素。又 $N_t=A\Vert Q_t\Vert1$，所以任意宽度 $k$ 的素数块，放在整个区间中一起考虑，至多有 $L+H+2$ 种可能。确实，若起点在 $A$ 内，记录其起点即可。由 (3)，对 $T$ 充分大时这样的块不会碰到最后两位。完全处于循环中的块由起点模 $H$ 决定。

对碰到最后两位的块，还须注意最后一位是固定的 1，倒数第二位是 $Q_t$ 的个位，由 $BQ_t\equiv1\bmod10$ 固定。且 $d_t\bmod H$ 固定。因此只需知道块终止在这两位中的哪一位。

据此可得整段内所有这些素因数只保留一份时的界
$$
 \sum_{p\in\bigcup_{t\in\mathcal E}\mathcal R_t}\log p
 \ \le\ (L+H+2)\sum_{k\ll\sqrt{WL}} k
 \ \ll H W L. \tag{4}
$$

## 4. 重复部分的两个上界

设 $\mathcal S\subseteq\mathcal E$ 有 $s$ 项，令 $b_p=\#\{t\in\mathcal S:p\in\mathcal R_t\}$。则
$$
 \sum_p\max(b_p-1,0)\log p
 \ \ll\ \min\{HT^{3/2},\ s^2 H\sqrt T\}. \tag{5}
$$

令 $x=10^H,\ y=-A10^{r+1}$。则 $y x^t\equiv1\bmod B Q_t$，$\log|xy|\ll H$。二者乘法独立，因为 $A=a(m)$ 不会是 10 的幂。记 $m_p=\operatorname{ord}_p(x)$。一旦 $b_p\ge2$，$m_p$ 整除两次出现的下标差，所以 $m_p\le T$ 且 $b_p-1\le T/m_p$。

由[重复量估计第 2 节](Overlap.md#2-先把会重复的素数幂放在一起)，所有出现过、$m_p\le U$ 的素数的对数之和至多为 $O(H U^{3/2})$。这里可直接追踪常数。在边长 $\lfloor\sqrt U\rfloor$ 的格点正方形内取 $x^i y^j$，因模 $p$ 时它们都在阶至多为 $U$ 的子群里，存在两个不同格点取值相同。约掉共同的幂后，只需 $O(U)$ 个可能的非零差，每个差的绝对值的对数至多为 $O(H\sqrt U)$。以 $U=T,T/2,\ldots$ 按 $U/2<m_p\le U$ 求和，即得 (5) 的第一项。

对两个具体下标 $t_1<t_2$，令 $M$ 为共同素因数的乘积。模 $M$ 时 $y=x^{-t_1}$，且 $x^{t_2-t_1}=1$。这次可以在整个模数 $M$ 上用一次抽屉原理，得到 $\log M\ll H\sqrt T$。对所有下标对求和，利用 $b-1\le\binom b2$，即得 (5) 的第二项。

## 5. 不留 $\sqrt T$ 的误差项

合并 (2)、(4)、(5)，再除以 $W=HT$，对每个 $\mathcal S$ 都有
$$
 s\le C_0\left(HL+\min\{\sqrt T,\ s^2/\sqrt T\}\right) . \tag{6}
$$
可取绝对常数 $C_0\ge1$。若 $\sqrt T\le 16 C_0^2 HL$，直接取 $\mathcal S=\mathcal E$，用第一项即得 (1)。否则若 $|\mathcal E|\ge\lceil 3C_0 HL\rceil$，就只取恰好 $s=\lceil 3C_0 HL\rceil$ 项。这时 $C_0s/\sqrt T\le1/4$，代入 (6) 的第二项得到 $s\le s/3+s/4$，矛盾。这种选择子集的方法使常数不依赖前缀。

**全数列的推论。** 若再用[长重复串的纸面证明](SparseEnds.md#6-整个不动点有一段长重复)，整条等差数列中合数商给出不动点的总数为 $O(HL\log(2H))$。事实上，当 $d_t$ 充分大且 $d_t\ge (10H)^{10}$ 时，可从 $Q_t$ 的前 $d_t-1$ 位中取完整的 $H$ 位循环，把余段及最后两位作为结尾。该文第 6 节可取 $\rho=1/10,\lambda=1/2$。于是 $N_t$ 有一个素因数有 $d_t+o(d_t)$ 位，既大于 $m$，又超过 $\sqrt{Q_t}$。由[拆分判据](TailWidth.md#3-一个特别大的素因数)得 $Q_t$ 为素数。对剩余范围用 (1) 按倍数为 2 的区间求和，另计 $t=0$ 即可。此推论不提供能直接执行的绝对截止值。

**对正幂筛选的影响。** 在[同时控制两端素因数](LargePart.md#5-同时控制最小素因数和不同素因数个数)的构造中，取 $T=\lfloor X^a\rfloor$，$a>1$ 固定。合数商也能给出不动点的下标，每个前缀至多 $O(X\log X)$ 个，所有前缀合计至多 $O(X^2\log X)$ 个。这是相对该文 $T\nu\mathcal M$ 个候选的低阶项。删去这些下标后保留同阶的前缀数与候选数，且剩下每个下标给出不动点当且仅当商是素数。此扣除是计数论证，不提供提前辨认素数的算法。

本页的估计未在 Lean 中形式化。尤其是 (1) 完全允许还存在单个例外，不能由这个上界断言所有合数商均不产生不动点。
