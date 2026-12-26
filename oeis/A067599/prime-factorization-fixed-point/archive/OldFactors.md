# 一个旧素因子连同它的全部幂次能占多少

取任一[可行前缀](Progression.md)，沿着给出整数商的等差数列写成
$$
 F_t=1+bx^t,\qquad Q_t=F_t/B,\qquad x=10^h,\quad b=A10^D,\quad t\ge0.
$$
具体的[两族](Phase.md)取 $(A,D,h,B)=(37,667,930,2177)$ 或 $(74,137,199,2391)$。如[连续候选数的证明](Overlap.md)所述，$x,-b$ 乘法独立。下列结论也适用于任意固定的正整数 $b,x,B$，只要求 $x$ 是大于 1 的偶数，$x,-b$ 乘法独立，且全部 $Q_t$ 都是整数。常数可以依赖这些固定参数。

对 $p\mid F_t$，记 $m_p=\operatorname{ord}_p(x)$。注意这是按**分子**定义的周期。若 $p\nmid B$，它也等于素数 $p$ 在商中的出现周期。若 $p$ 在此前的某个商 $Q_j$ 出现过，仍然有 $m_p\mid t-j$。

## 1. 结论

对于任意正整数 $t,M$ 有
$$
 \boxed{\quad \sum_{\substack{p\mid F_t\\m_p\mid M}}v_p(F_t)\log p
 \ \ll\ \frac{M\,\log^2(2tM)}{\log^3(2M)} .\quad} \tag{1}
$$
左边取出所有周期整除 $M$ 的素数，把它们在本项的**全部幂次**都算进去。即便此前只有 $p$ 的一次幂出现过，这里也不会漏掉后来升高的幂次。

例如 $1\le M\le t$ 时，右边一致为 $O(t/\log(2t))$。因而当 $t$ 充分大，必有下列两种情况之一。

* $Q_t$ 有一个素因子从未整除过 $Q_0,\ldots,Q_{t-1}$。
* $Q_t$ 至少有 $c\log t$ 个不同素因子，而且它们的 $m_p$ 至少有这么多个**不同取值**，其中 $c>0$ 固定。

事实上，可以进一步要求第二条中的不同周期都超过 $c'\sqrt{t\log t}$，其中 $c'>0$ 充分小。把 (1) 从 $M=1$ 加到 $H=\lfloor c'\sqrt{t\log t}\rfloor$，按二进制区间求和，上界为
$O(H^2\log^2(2tH)/\log^3(2H))=O((c')^2 t)$。
所以对数总量 $\log Q_t=t\log x+O(1)$ 至少还有一半来自更大的周期。若没有新素因子，这些周期都不超过 $t$，每个取值最多占 $O(t/\log t)$，即得结论。同样，总有一个素因子满足 $p>m_p>c'\sqrt{t\log t}$。

还可在第二条中把周期按整除关系合并。若取若干 $M_j\le t$，要求每个周期至少整除其中一个，仍需要至少 $c\log t$ 个 $M_j$。

这两种情况都容许合数。此处没有证明出现素数项。下面用插值行列式证明，出发点是 [Bugeaud 关于两个对数的论文，定理 1 的证明](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C29F69887B6E1FDAFA5557110BBA8433/S0010437X02000416a.pdf/linear-forms-in-two-m-adic-logarithms-and-applications-to-diophantine-problems.pdf#page=5)。这里让同一个行列式处理整批不同的素数，并按各自的赋值截断。为交代参数范围，给出独立推导。

## 2. 带一个自由门槛的行列式估计

置 $y=-1/b$。对 $p\mid F_t$ 且 $m_p\mid M$，记
$$
 e_p=v_p(F_t),\qquad a_p=\min(e_p,v_p(x^M-1)),\qquad W_p=a_p\log p.
$$
这些素数都是奇数。对任意实数 $w\ge1$，我们证明
$$
 \boxed{\quad
 \sum_{\substack{p\mid F_t,\ m_p\mid M\\ W_p\ge w}} e_p\log p
 \ \ll\ \frac{M}{w}\left(1+\frac{\log(2t)}{w}\right)^2 .\quad} \tag{2}
$$
若集合非空，则 $w\ll\sqrt M$。理由是模 $p^{a_p}$ 时 $x^M=1,\ x^t=y$，故 $x,y$ 生成的群至多有 $M$ 个元素。对 $0\le r,s\le\lfloor\sqrt M\rfloor$ 的 $x^r y^s$ 使用抽屉原理，取两个模意义下相同的值，相减并清除分母。得到一个非零整数，绝对值至多为 $\exp(O(\sqrt M))$，且被 $p^{a_p}$ 整除。

取足够大的固定常数 $C_1,C_2$，选法在第 4 节说明。记
$$
 L=\left\lceil C_1(1+\log(2t)/w)\right\rceil,\qquad
 K=\left\lceil C_2 LM/w^2\right\rceil,\quad
 N=KL,\quad R=\lceil 2\sqrt{MN}\rceil .
$$
于是 $R\ll L M/w$。若 $t\le4R$，则直接用 $\log F_t\ll t$ 得到 (2)。以下假设 $t>4R$，并令 $L\ge16,\ N\ge32$。

考虑所有 $|r|,|s|\le R$ 且 $M\mid r+ts$ 的整数对组成的集合 $E$。从 $[0,R]^2$ 的整数点中取 $r+ts$ 模 $M$ 的最大一类，各点减去这一类中的同一个点，得
$$
 |E|\ge (R+1)^2/M>4N.
$$
每个格点 $u=(r,s)$ 对应
$$
 Z_u=(r+ts)/M,\qquad Y_u=x^r y^s .
$$
在 $E+E$ 上，所有 $Z_u$ 都是不同的整数，因为 $t>4R$。所有 $|Y_u|$ 也互异，因为 $x,-b$ 乘法独立。

## 3. 选出非零行列式

把 $E+E$ 的点作为列，把单项式 $Z^k Y^l$，$0\le k<K,\ 0\le l<L$ 作为行，代入 $(Z_u,Y_u)$。该矩阵的秩为 $N$。

反设有一个相应的非零多项式 $P$ 在全部点为零，去掉其中的 $Y$ 因子。对 $v\in E$，所有
$$
 P_v(Z,Y)=P(Z+Z_v,YY_v)
$$
都在 $E$ 的点上为零，且包括 $P=P_0$。它们没有共同的非常数因子。否则取一个共同不可约因子 $G$，在复数上分解。对每个 $v$，反向平移 $G(Z-Z_v,Y/Y_v)$ 都是 $P$ 的因子。这些因子两两不相伴。若两个相伴，将给出
$G(Z+d,cY)=aG(Z,Y)$，其中 $d\ne0,\ |c|\ne1,\ a\ne0$。
看各个 $Y$ 次数的系数在 $Z$ 上的最高项，得到每个出现的次数 $j$ 都满足 $c^j=a$，故只能有一个次数。又 $Y\nmid G$，所以 $G$ 只依赖 $Z$，而非常数多项式没有非零平移周期。这样 $P$ 将有超过 $4N$ 个不同的不可约因子，超出总次数。

因而可取各 $P_v$ 的一个线性组合 $Q$ 与 $P$ 互素。只需避开由 $P$ 的每个不可约因子确定的有限多个真线性子空间。若 $P$ 或 $Q$ 只依赖 $Z$，用 $|E|>K$ 就已矛盾。否则对 $Y$ 取结式，得到次数至多 $2(K-1)(L-1)$ 的非零 $Z$ 多项式，而每个 $v\in E$ 的 $Z_v$ 都是它的根，仍然矛盾。这证明了秩的断言。

取 $N$ 列，使得相应的行列式 $\Delta$ 非零。

## 4. 比较所有素数的贡献

先将每一列乘以 $(xb)^{2RL}$，得到非零整数行列式 $\Delta_0$。因 $|Z_u|\le 2R(1+t)$、$4R<t$、$N\le R^2$，按排列展开有
$$
 \log|\Delta_0|\le C_0N\big(K\log(2t)+LR\big), \tag{3}
$$
其中 $C_0$ 只依赖 $x,b$，与 $C_1,C_2$ 无关。

对 (2) 中的每个 $p$，所乘因子都是单位。由 $y\equiv x^t\bmod p^{e_p}$ 有
$$
 Y_u^l\equiv (x^{Ml})^{Z_u}\pmod{p^{e_p}}.
$$
令 $D=\lfloor N/4\rfloor,\ d_p=\min(e_p,D a_p)$。模 $p^{d_p}$ 时，右侧等于
$$
 \sum_{j=0}^{D-1}\binom{Z_u}{j}(x^{Ml}-1)^j .
$$
负整数 $Z_u$ 时也成立，可在截断多项式环里用 $(1+X)^{-1}=1-X+X^2-\cdots$。每项作为 $Z_u$ 的多项式都具有分母与 $p$ 互素的系数，因为 $v_p(j!)\le j/(p-1)$，而 $v_p(x^{Ml}-1)\ge a_p$，对 $l=0$ 直接取常数项。

因此每一行模 $p^{d_p}$ 都属于由 $Z_u^j,\ 0\le j<K+D$ 张成的模。具体地，把原行写成对应的多项式取值向量加上每项都被 $p^{d_p}$ 整除的误差向量。在行列式的多线性展开中，超过 $K+D$ 个多项式向量的项严格为零。其余项至少有 $N/2$ 个误差向量，故
$$
 \frac N2\sum_p \min(e_p,D a_p)\log p\le\log|\Delta_0|.
$$
这里求和只取 (2) 中的素数。由 (3) 并除以 $N^2/2$，得
$$
 \frac1N\sum_p\min(e_p,D a_p)\log p
 \le 2C_0\left(\frac{\log(2t)}{L}+\frac R K\right)
 \le 2C_0 w\left(\frac1{C_1}+\frac3{\sqrt{C_2}}\right).
$$
用到了 $R\le3\sqrt{MN}$。先把 $C_1,C_2$ 取得足够大，令右边小于 $w/8$。若任何一项截断到 $D a_p$，它单独的贡献就至少为 $D w/N\ge w/8$，矛盾。于是全部 $e_p$ 原封不动地留在左边。再用 $Nw\ll L^2 M/w$，即得 (2)。

## 5. 除去门槛

对 $p\ge M^{1/4}$，在 (2) 中取 $w=\max(1,(\log M)/4)$，因 $p\ge3$，它们都被计入。于是这部分满足 (1)。对 $p<M^{1/4}$，若 $p\mid F_t$，在 (2) 中改取 $M'=p-1,\ w=1$，得到
$$
 v_p(F_t)\log p\ll p\log^2(2t).
$$
小素数的贡献合计 $\ll\sqrt M\log^2(2t)$，也被 (1) 右侧吸收。

整篇是纸面推导。特别是第 3 节的秩论证和第 4 节的同时截断还没有形式化。
