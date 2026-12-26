# 编码无平方因子时，整数商的平均个数仍然发散

沿用[整数商的平均个数](Divergence.md)里的两个外部输入，包括[依赖规模的比较 (U)](ShiftUniform.md)和文中所用数域的 GRH。比较 (U) 超出了 Hughes 预印本对固定精度的原始表述，这里仍将它列作条件。以下为纸面证明。

取 $G=3^9,\ N\equiv1\bmod42,\ X=10^N,\ x=0.3X,\ L=\log x,\ u=\log L$，固定 $b\ge50$，记
$$
 m=Gl,\quad A=a(m)=390X+10l+1,\quad B=m-10,\quad
 H=390GX+G+100,\qquad GA=10B+H .
$$
**结论。** 令 $l$ 限于 $(x,2x]$ 中的素数，再要求
$$
 \boxed{\quad l\equiv2\bmod9,\qquad A\text{ 无平方因子}.\quad} \tag{1}
$$
仍有
$$
 \sum_l\operatorname{dens}\{d\ge1: Q_d(m)\in\mathbb N,\ P^-(Q_d(m))>u^b\}
 \gg_b \frac1{L u\log u},\qquad
 Q_d(m)=\frac{A10^{d+1}+1}B . \tag{2}
$$
实际上只计[原构造](Divergence.md#2-把位数的冲突变成一个权重)给出的下标类就已足够。这样 $A$ 是奇数，且 $A\equiv3+2+1=6\bmod9$。不同的 $l$ 对应不同 $A$，不同 $N$ 对应的 $A$ 区间互不相交。因此所有入选编码都可以同时应用[三个前缀的不等式](TripleOverlap.md)。

## 1. 对小素数添加限制

沿用原构造的 $W=u^b,\ V=\exp(200b(\log u)^2),\ w=L^{200(\log u)^3}$ 及 $S,j,f_j,g_j,U,P,Z_U,\mathcal M_j$。分母 $B=UP$ 的全部素因数超过 $L^{40}$，$P$ 是最后加入的大素数，$g_j(B)>0$ 保证 $(B,H)=1$。原文第 2 至 4 节的局部检验、权重均值及选 $U$ 的方法不变。以下引用的原式号均为 [Divergence.md](Divergence.md) 中的编号。

在[原第 5 节](Divergence.md#5-最后一个大素数及小因子筛选)，先把模 $3G$ 的规定换成
$UP\equiv2G-10\bmod 9G$。它仍是单位类，保证 $l\equiv2\bmod9$。对于 $7\le q\le W$ 的每个素数，增加一个坏事件
$$
 10UP\equiv-H\bmod q^2 . \tag{3}
$$
若 $q\mid H$ 则这个事件不可能。特别是 $q=7$ 时，$H\equiv42\bmod49$，所以原来在 7 处调节二次特征的余地全部保留。2、5 不整除 $A$，3 已经恰好整除一次。

在原 (14) 中将 $3G$ 换成 $9G$，并把 $7\le q\le W$ 的每个局部下界改为
$$
 1-\frac2{q-1}-\frac1{q(q-1)} .
$$
与原式相比只差一个有正下界的乘积。每个 $q$ 按原有坏类与 (3) 的并集处理，重合的类只用原有的较粗限制。从 7 到 $w$ 的局部坏概率之和仍为 $O(\log u)$。Bonferroni 截断阶数可取充分大的固定常数乘 $\log u$，相邻截断差仍小于 $u^{-50}$。具体地，在原文完整根数权下，每个单位类的质量至多为均匀质量的两倍，截断差不超过
$$
 \frac2{h!}\left(\sum_{7\le q\le w,\ q\ {\rm prime}}3/(q-1)\right)^h.
$$
内层截断 $s(P)=s$ 的误差求和中，可把外层每个与 $sv$ 互素的素数的因子换成 $1+3/(q-1)$。对 $q\mid sv$ 直接用事件的概率不超过 1，仍付 $2^{\omega(sv)}$。这些改变至多增加固定的 $u$ 次幂，内层截断本身比任何固定负幂都小。局部概率计算中加入的分圆模数至多为 $9G w^{2h}$，所有有效误差仍为 $Z_U^{1/2}X^{o(1)}$。排除不满足阶条件的素数时仍可忽略全部附加限制。因此原 (13) 保持同阶下界。

## 2. 真素数权及中等素数

[原第 6 节](Divergence.md#6-真素数权的替换与去重)的 (16) 和区间计重不变。用 (U) 时，$l$ 的条件仍为单位类限制，且在每个 $7\le q\le W$ 至多排除两个互不相交的单位类，一个模 $q$，另一个模 $q^2$。若 $q$ 处某个类不是单位类，直接删去该坏事件。固定 $U$ 时，原 (17) 对模数 $k$ 中指数不超过 2 的情形仍给出
$$
 \sum_{\substack{P\in\mathcal J_U,\ P\ {\rm prime}\\P\equiv c\bmod k}}g_j(P)
 \ll \frac{Z_U}L\frac{C^{\omega(k)}\log W}{\varphi(k)}
       + Z_U^{1/2}X^{o(1)} \tag{4}
$$
其中 $(c,k)=1$，所用 $k$ 均不超过 $L^{13}$。为看清指数 2 的影响，在原 (17) 的
$\sum_{P^+(s)\le W}1/\varphi(\operatorname{lcm}(s,k))$
中，一个 $q^a\parallel k$ 对应的因子至多为
$$
 \frac{a+1}{\varphi(q^a)}+\sum_{e>a}\frac1{\varphi(q^e)}
 \le\frac4{\varphi(q^a)} .
$$
其余因子合计 $O(\log W)$。分裂域的次数估计未变，因为只需将分圆部分扩大到 $\operatorname{lcm}(s,k)$。

对原 (5) 和本页 (3) 两种局部禁类的并作外层截断，所需模数至多为 $9G W^{2(h_1+1)}=L^{o(1)}$。按 (4)，相邻截断差与原文相同，只需放大绝对常数 $C$，因为每个素数按两种模数求和至多付 $2C/(q-1)$。故用 (U) 得到的 $\Lambda(l)$ 加权下界仍为
$$
 \gg_b X\mathcal M_j/(L\log W) . \tag{5}
$$

现在分别扣去 $W<q\le L^6$ 的 (3)。只保留这一个条件、忽略其余局部限制作上界。它若可能，给出模 $q^2$ 的单位类。整组作 (U) 的真素数权比较，求和多出的次数至多 $L^6$，原误差预算仍足够。模型侧用 $\Lambda_w(l)\ll\log w$，固定 $U$ 后由 (4) 对 $P$ 估计。按原 (11) 对 $U$ 及区间分解计重，合计
$$
 \ll \frac{X\mathcal M_j}{L}\,\log w\log W
 \sum_{q>W}1/\varphi(q^2)+o\left(\frac{X\mathcal M_j}{L\log W}\right)
 =o\left(\frac{X\mathcal M_j}{L\log W}\right).
$$
这里对素数求和，$\sum_{q>W}1/\varphi(q^2)\ll1/W$，且 $\log w=200u(\log u)^3$。含平方因子的 $B$ 与原文一样，在真素数权和模型权下都可直接舍去。

## 3. 剩下的大素数

对 $L^6<q\le X^{1/10}$，直接用 $\Lambda(l)\ll L$ 和 $g_j(P)\le V$。若 $q\mid U$，则 $q\nmid H$，因此 (3) 不可能。若 $q\nmid U$，则 (3) 指定了 $P$ 的一个模 $q^2$ 的类。它如不是单位类，则只可能 $P=q$，与 $P\gg X^{0.79}$ 矛盾。其余用 Brun–Titchmarsh 得到 $O(Z_U/(q^2 L))$ 个素数。因为 $V=L^{o(1)}$，这部分的总损失为
$$
 \ll X\mathcal M_j V\sum_{q>L^6}q^{-2}
 =o(X\mathcal M_j/(L\log W)).
$$
对 $q>X^{1/10}$，满足 $q^2\mid A$ 的正整数 $A\ll X$ 合计至多 $O(X^{9/10})$ 个。同一个 $N$ 内 $A$ 决定 $l$。原 (16) 的总权重逐个 $B$ 至多为 $V^{12u}$，即使再乘 $O(L)$，仍为 $X^{o(1)}$。因此 (5) 仍成立。

最后，排除 $\{t(p):p\mid B\}$ 之间的冲突、去除真素数幂以及对 $j$ 取平均的步骤不变。扣除时都可舍去新增限制，原有的误差上界仍适用。由原 (4) 即得 (2)。
