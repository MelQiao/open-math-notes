# 用参考项的乘法阶限制有限覆盖

两条[候选数列](Phase.md)分别为
$$
 Q_t=(A10^{D+Ht}+1)/B,\qquad V=A10^{D+Ht_0},\qquad t\ge0 .
$$

| $A$ | $D$ | $H$ | $B$ | 参考下标 $t_0$ | $Q_{t_0}$ 的二进制位数 |
|---:|---:|---:|---:|---:|---:|
| 37 | 667 | 930 | 2177 | 0 | 2210 |
| 74 | 137 | 199 | 2391 | 3 | 2434 |

一个素数 $p$ 若曾整除一项，就称它有命中。给它配上两个数
$$
 m_p=\operatorname{ord}_{Bp}(10^H),\qquad n_p=\operatorname{ord}_{Bp}(-V).
$$
两个阶都存在。即使 $p\mid B$，取模时仍保留 $Bp$ 中重复的素因子。

## 1. 结论

**先固定一族。** 存在只取决于参考项的有限素数集 $S$。对第一族 $|S|\le69$，对第二族 $|S|\le76$。每个 $\ell\in S$ 都至少为 $10^7$，且 $\prod_{\ell\in S}\ell\le Q_{t_0}$。记
$$
 \mathcal E=\{p>10^{20}:p\text{ 有命中},\quad
      n_p>1,\quad n_p\text{ 的所有素因子都在 }S\}.
$$
任取至多 $10^9$ 个旧下标，以及任意有限张 $\mathcal E$ 以外的素数表。存在一条无穷等差数列的下标 $t$，每一个都同时满足

* $Q_t$ 与参考项、全部指定旧项互素。
* $Q_t$ 不被表中任何素数整除，每个素因子都大于 $10^{20}$。

因此若某个有限素数表能覆盖所有下标，必有**超过十亿个不同素数**在 $\mathcal E$ 中。否则给其中每个有命中的例外素数指定一个它曾命中的旧下标即可。第 4 节还给出更强的加权条件。例如，若表中落在 $\mathcal E$ 的每个 $p$ 都满足 $n_p$ 至少有两个不同素因子，那么这样的 $p$ 必须超过 $10^{18}$ 个。

这些例外素数满足
$$
 \#\{p\in\mathcal E:p\le X\}\ll_{V,S}\sqrt X(\log X)^{|S|-2}.
 \tag{1}
$$
特别是对每个 $\epsilon>0$，它们的 $p^{-1/2-\epsilon}$ 之和收敛。隐常数不适合用来估计具体范围内的数量。稀少本身不足以排除覆盖，式 (1) 也不限制每个素数能覆盖的下标比例。这里的约束在于同一个 $S$ 适用于所有表和所有旧下标，并能用乘法阶和第 4 节的权重检验。没有把[另一种分层定理](OuterCover.md)允许的整张表并入本定理。

本节数值使用[两次大模幂计算](Billion.md)。第 6 节列出只依赖 Lean 的版本。两种版本均没有证明存在素数项。

## 2. 两个阶各自表示什么

模 $Bp$ 有 $(-V)(10^H)^{z-t_0}=1$，恰当且仅当 $p\mid Q_z$。负指数用逆元解释。只要有一次命中，$V$ 和 $10$ 都可逆。由此

$$
 p\mid Q_t\iff t\equiv z\pmod {m_p},\qquad
 n_p=\frac{m_p}{\gcd(m_p,|z-t_0|)}. \tag{2}
$$

也就是说，$m_p$ 是完整的命中周期，$n_p$ 恰好记录该命中离参考下标还差哪些素数幂。特别地 $n_p=1$ 当且仅当 $p\mid Q_{t_0}$。若 $p\nmid B$，因 $10^H\equiv -V\equiv1\bmod B$，两个阶可以直接在模 $p$ 下计算，均整除 $p-1$。一般总有 $m_p\le p$，见[周期证明](Screening.md)。

置 $P=2^{32}$，$K=10^9$。沿用[模幂证书](Billion.md#1-模幂证书)中的
$$
 C_\ell=\left\lfloor\frac{2434}{\lfloor\log_2\ell\rfloor}\right\rfloor,\qquad
 E_\ell=\begin{cases}
 C_\ell & \ell<10^7,\\
 \min(C_\ell,1+\lfloor(K+10^6)/(\ell-1)\rfloor)&10^7\le\ell\le P,\\
 0&\ell>P.
 \end{cases}
$$
已验证
$$
 L=\prod_{\ell\le P,\ \ell\ {\rm prime}}\ell^{E_\ell},\qquad
 \gcd(Q_{t_0},10^{HL}-1)=1.
$$
对 $Q_{t_0}$ 的每个素因子 $f$，都有 $m_f\nmid L$。选一个 $\ell$ 使 $v_\ell(m_f)>E_\ell$，例如选其中最小的一个。把选出的素数去重就得到 $S$。这一定义不需要先分解参考项来证明选择存在。

由于 $m_f\le f\le Q_{t_0}<2^{2434}$，每个 $\ell$ 都满足 $v_\ell(m_f)\le C_\ell$。因此选出的 $\ell$ 至少为 $10^7$。若 $\ell\le P$，必有
$$
 E_\ell=1+\lfloor(K+10^6)/(\ell-1)\rfloor,\qquad \ell^2\mid m_f.
$$
此时 $f\ge10^{14}>P$。若 $\ell>P$，也有 $f>P$。比较参考项的二进制位数，每族的 $f$ 分别至多有 $\lfloor2210/32\rfloor=69$ 和 $\lfloor2434/32\rfloor=76$ 个。每个被选的 $\ell$ 都不超过对应的 $f$，从而得到乘积上界。

## 3. 只改动选中的素数坐标

合并全部表、所有 $p\le10^{20}$、参考项的素因子以及指定旧项的素因子。舍去没有命中的素数，剩下有限集 $F$。设指定旧下标数为 $J\le K$。只涉及有限多个周期，它们的最小公倍数可按素数幂分开。对 $\ell\notin S$，保持 $t$ 与 $t_0$ 在该坐标上完全相同，即 $t\equiv t_0\bmod\ell^{\max_{p\in F}v_\ell(m_p)}$。对 $\ell\in S$，指定第一个不同的数字
$$
 t\equiv t_0+\ell^i b\bmod \ell^{i+1},\quad 1\le b<\ell,\qquad
 i\in I_\ell=\begin{cases}
 \{1,\ldots,E_\ell\}&\ell\le P,\\
 \{0\}&\ell>P .
 \end{cases} \tag{3}
$$
各个二元组 $(i,b)$ 对应不相交的类。以下每次删除一个类时，都只在本坐标内删除。

* 对每个旧下标 $z$，删除含 $z$ 的类，至多一个。
* 若 $\ell\le P$，对每个 $p\le10^{20}$ 且 $\ell^2\mid m_p$ 的素数，选它的任一命中下标 $z_p$，删除含 $z_p$ 的类。这些素数都满足 $p\equiv1\bmod\ell^2$，故至多有 $10^6$ 个。
* 若 $\ell>P$，对每个 $p\le10^{20}$ 且 $\ell\mid m_p$ 的素数同样处理。按[小素数容斥](Billion.md#2-假设存在一个覆盖)，至多有 $3\,229\,489\,084$ 个。

各坐标剩余类数至少为
$$
 T_\ell=\begin{cases}
 E_\ell(\ell-1)-10^6-J&\ell\le P,\\
 \ell-1-3\,229\,489\,084-J&\ell>P .
 \end{cases}
 \qquad T_\ell>K-J . \tag{4}
$$
在每个坐标任选一个剩余类并任意补全更高位。中国剩余定理给出一条无穷等差数列。

首先，参考项的因子 $f$ 不再命中。它选出的 $\ell$ 满足 $i<v_\ell(m_f)$，式 (3) 已改变其命中余数。其次，若 $p\in F$ 现在命中，由 (2) 有 $n_p>1$，且 $\ell\mid n_p$ 必然要求
$$
 \ell\in S,\quad i=v_\ell(m_p)-v_\ell(n_p)\in I_\ell . \tag{5}
$$
此时当前的 $(i,b)$ 必然包含 $p$ 的每个命中下标，因为 $i+1\le v_\ell(m_p)$。若 $p$ 整除过旧项，这个类已经被删除。若 $p\le10^{20}$，由 (3) 知 $v_\ell(m_p)$ 在两种情况下分别至少为 2 和 1，该类也已经被删除。故新命中的素数必属 $\mathcal E$，并且不整除任何旧项。这就证明了第 1 节的避开结论。

## 4. 加权条件与一个大小限制

继续允许另外加入一张有限表 $G\subset\mathcal E$。把不符合 (5) 的素数从 $G$ 中删去。令
$$
 w(n)=\prod_{\ell^a\parallel n}\frac1{T_\ell\ell^{a-1}}\qquad(n>1)
$$
其中乘积只对 $a\ge1$ 取。若
$$
 \sum_{p\in G}w(n_p)<1, \tag{6}
$$
则仍有一整条等差数列同时避开全部条件。

确实，在每个 $\ell\in S$ 上独立均匀选择剩余二元组，给定该二元组后，独立均匀补足这个坐标的更高位。对 $\ell^a\parallel n_p$，命中 $p$ 要求所选二元组与某一固定命中下标相符，至多一种选择。再由 (5)，还要给对 $a-1$ 个更高位。概率至多为 $1/(T_\ell\ell^{a-1})$。同一个 $p$ 在不同坐标上的限制彼此独立，故概率至多为 $w(n_p)$。对不同 $p$ 用并集上界，这一步无需独立。取 $J=0$，若 $G$ 中每个 $n_p$ 都至少有 $r$ 个不同素因子，$w(n_p)<10^{-9r}$，由此得出开头的计数结论。

还可对表中素数的大小加一条必要条件。令 $s=|S|\ge1$，对 $n>1$ 写 $a_\ell=v_\ell(n)$。若所有 $p\in G$ 都满足
$$
 \log p\ \ge\ \log(V+1)
 \prod_{\ell\mid n_p}\left(2s\,\frac{\ell}{T_\ell}\,a_\ell(a_\ell+1)\right),
 \qquad a_\ell=v_\ell(n_p), \tag{7}
$$
那么它们也可以全加进表里。这里乘积对不同素因子取。固定 $n_p=n$ 后，这些 $p$ 的乘积整除 $|(-V)^n-1|$，故其对数之和至多为 $n\log(V+1)$。按 $n$ 分组，再乘 $w(n)$，(6) 的左边至多为
$$
 \prod_{\ell\in S}
 \left(1+\frac1{2s}\sum_{a\ge1}\frac1{a(a+1)}\right)-1
 =\left(1+\frac1{2s}\right)^s-1<1.
$$
特别地即使允许十亿个旧下标，余下若要构成覆盖也必须有违反 (7) 的素数。式 (7) 只约束 $p$ 与阶的关系，不能给出 $p$ 的统一常数上界。

## 5. 例外集合的大小

在 $X<p\le 2X$ 上计数。每个 $n=n_p$ 都整除 $p-1$。任何 $[Y,2Y)$ 中素因子只来自 $S$ 的正整数个数为 $O_S((1+\log Y)^{s-1})$。固定前 $s-1$ 个指数，最后一个至多两种选法。

对 $n\le\sqrt X$，由第 4 节的乘积整除，每个 $n$ 贡献至多 $n\log(V+1)/\log X$ 个素数。对 $n$ 按倍数为 2 的区间求和，得到 $O_{V,S}(\sqrt X(\log X)^{s-2})$。

对 $\sqrt X<n\le X^{3/4}$，用 $p\equiv1\bmod n$ 和 [Brun–Titchmarsh 不等式，定理 2.2](https://ems.press/content/serial-article-files/39043#page=5)，每个 $n$ 贡献至多
$$
 \frac{2X}{\varphi(n)\log(X/n)}\ll_S\frac{X}{n\log X},
$$
因为 $\varphi(n)/n\ge\prod_{\ell\in S}(1-1/\ell)>0$。按相同区间求和得到同阶估计。对 $X^{3/4}<n\le2X$，逐个 $n$ 用 $2X/n$，共 $O_S(X^{1/4}(\log X)^s)$。最后对 $p$ 的区间求和得到 (1)。这里所有对数均为自然对数，标底数者除外。

## 6. 形式验证的边界

[OrderMove.lean](OrderMove.lean) 证明当 $p\mid Q_{t_0+u}$ 时，对每个 $n$ 都有 $n_p\mid n\iff m_p\mid un$，并证明如何保留指定素数上的余数。[OrderSupport.lean](OrderSupport.lean) 选出每个参考项素因子需要改变的一个素数坐标。[OrderTable.lean](OrderTable.lean) 证明选择发生在给定旧下标和有限表之前，且得到同一条等差数列。[OrderSize.lean](OrderSize.lean) 给出集合大小和最小元素的控制。

[OrderPair.lean](OrderPair.lean) 的 `Span.first_narrow` 和 `Span.second_narrow` 使用[已有的内核证书](Screening.md)，分别给出

* $|S|\le110$ 和 $|S|\le121$，两族都有 $\ell>4096$。
* 包括参考下标在内可指定至多 $2^{20}$ 个旧下标。在所得等差数列上，每项与这些旧项均互素。对于任意事先指定的有限表，其中仍能命中的每个素数都有 $n_p>1$，且 $n_p$ 的素因子全部在 $S$ 内。

这里 Lean 中的 $P$ 表示选出素数的乘积，和第 2 节表示 $2^{32}$ 的局部记号不同。$10^{20}$ 的门槛、十亿个旧下标、69 和 76 的上界、加权条件及渐近计数为纸面推导。大模幂计算没有作为公理加入 Lean。
