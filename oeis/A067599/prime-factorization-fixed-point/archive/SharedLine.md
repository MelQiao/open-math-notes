# 从同一个末素数反推，能得到多少个不动点

设 $q$ 是素数，$\ell$ 是十进制位数。以下的解都满足 $n\ge2$ 和 $a(n)=n$。

**结论一。** 给定 $q\ge10^{91}$，至多有**两个**不同的解同时满足下列条件。

* 最大素因数是 $q$。
* 不同素因数总共至多三个。

**结论二。** 允许任意多个不同素因数。考虑最后两个素因数各出现一次的解 $n=Mrq$，其中 $2\le M\le K$，$r<q$ 均为素数，$r$ 大于 $M$ 的所有素因数。若 $10^4q\ge K^4$，则给定这个 $q$，这样的解至多有 **$\ell(K)$ 个**。若 $M$ 只取素数幂，则在这个门槛下至多有三个解。

例如若 $K$ 是一个 10 位整数，$q$ 有至少 37 位，就可以用结论二。它给出一个依赖于位数的上界，无须列举 $M$。结论一给出的上界更小，也覆盖了倒数第二个素因数重复的情况。

这两个结论没有给出任何解。[已有的唯一性推导](SharedPrime.md)用子空间定理得到固定 $K$ 后充分大的 $q$ 至多对应一个解，但没有给出从哪里开始。下面用初等算术给出具体门槛。结论一和结论二所用的核心等式有 Lean 证明。结论二的计数是纸面证明。

## 1. 末位把模等式变成了等式

设 $Y=10^{\ell(q)+1}$。把所有解按 $m_i=n_i/q=M_i r_i$ 从大到小排列，记 $R_i=10^{\ell(r_i)}$，$A_i=a(M_i)$。[追加素数的公式](Progression.md)给出
$$
 (m_i-10)q=[10(A_iR_i+r_i)+1]Y+1 .
$$
可见 $q,m_i$ 与 10 互素。对 $i<j$，相减后由 $(q,Y)=1$ 知 $Y\mid m_i-m_j$，再利用两个编码均以 1 结尾，得某个正整数 $a_{ij}$ 满足
$$
 \begin{aligned}
 m_i-m_j&=10a_{ij}Y,\\
 A_iR_i+r_i-A_jR_j-r_j&=a_{ij}q,\\
 100a_{ij}&<M_i.
 \end{aligned} \tag{1}
$$
最后一行用了 $r_i<R_i\le Y/10$。特别地，$M_i\nmid M_j$，否则由第一行得 $M_i\mid a_{ij}$，与第三行矛盾。

取任意三项，分别写作 $Mr,Ns,Pv$，其中 $Mr>Ns>Pv$。记 $i=a_{13},\,j=a_{23},\,k=a_{12}$，故 $i=j+k$。设 $D$ 是三个位值 $10^{\ell(r)},10^{\ell(s)},10^{\ell(v)}$ 的最小值。将 (1) 前两行对 $D$ 取模得
$$
 Miq\equiv (P-M)v,\qquad Njq\equiv(P-N)v\pmod D.
$$
分别乘以 $Nj,Mi$，消去 $q$，又因 $(v,D)=1$，可以约去 $v$。结果为
$$
 NPj+MNk\equiv MPi\pmod D .
$$
两边都不超过 $K^2 i$，故当 $D>K^2i$ 时有
$$
 \boxed{\,NPj+MNk=MPi\,},\qquad
 \frac{1/N-1/P}{j}=\frac{1/M-1/P}{i}. \tag{2}
$$
从而在 (2) 适用于任意三项的一组解中，所有点 $(a_{it},1/M_i)$ 在一条直线上。这里 $t$ 表示该组最后一项，取 $a_{tt}=0$。

## 2. 三个素数幂不能同时成立

假定 $M,N,P$ 都是素数幂，三个底数分别小于 $r,s,v$ 中的最小者。若底数两两不同，(2) 给出 $M\mid j,\ N\mid i$，于是 $M\le j<N\le i<M$。

若有底数相同，先在 (2) 中把 $i,j,k$ 换成乘积差除以 $10Y$。得到
$$
 M^2(N-P)r+N^2(P-M)s+P^2(M-N)v=0. \tag{3}
$$
交换任意两项只会使整个左边变号。由 (1) 三个素数幂两两不同。因此可以找到一个素数 $p$，并把三项重新命名，使 $e=v_p(M)>f=v_p(N)>g=v_p(P)$。恰有两个底数相同时，取共同底数，$g=0$。全部相同时，直接按幂次排序。

(3) 的三项的 $p$ 进赋值依次是
$$
 2e+g,\quad 2f+g,\quad 2g+f .
$$
最后一个严格最小。除以 $p^{2g+f}$ 再模 $p$ 即矛盾。这个论证对一般的 $M,N,P$ 也有一个推论。对任何不整除 $rsv$ 的素数 $p$，$M,N,P$ 的 $p$ 进赋值至多取两个值。

## 3. 为什么 92 位足够

对不同素因数至多三个的解，最大素因数只出现一次，见 [SmallSupport.lean](SmallSupport.lean)。由[两素数分类](README.md#恰有两个不同质因数时为什么只剩两族)及[三素数归约](Progression.md)，写成 $n=mq$ 后，必有
$$
 m<10^{14}\qquad\text{或}\qquad m=Mr,\quad M=p^u<10^{10},
$$
后一种表示中 $p<r<q$，$r$ 在 $n$ 中只出现一次。

反设有三个解，余因子为 $m_1>m_2>m_3$。由末素数方程得 $Y\mid m_1-m_3$，而 $Y\ge10^{93}$，所以 $m_1$ 必有后一种表示。此时[较小前缀的下界](SharedPrime.md#2-较小前缀至少和商的平方根同阶)给出
$$
 Y<M_1^2\big(1+a(m_3)(m_3-10)\big).
$$
由 $10a(m_3)+10<m_3$ 知 $10Y<M_1^2m_3^2$，进而 $m_3>10^{37}$。故三个余因子均有后一种表示，且 $r_i>10^{27}$。取 $K=10^{10}$，则 $D\ge10^{28}>K^2i$。现在 (2) 成立，与第 2 节矛盾。结论一得证。

## 4. 允许任意多个素因数

现在证明结论二。若有解，则 $100(a(M)+1)<M$ 且 $a(M)\ge31$，见 [SharedPrefix.lean](SharedPrefix.lean)。故 $K>3200$。删去余因子最小的一个解，剩下 $t$ 个。如果 $t\le2$，两个上界都已成立。以下设 $t\ge3$。由 (1)，剩下的每个 $m_i>10Y$，所以
$$
 r_i>10Y/K>100q/K\ge K^3/100>K.
$$
这就保证任意三项都有 $D>K^3/100>K^2a_{ij}$，均满足 (2)。第 2 节已经排除了全部 $M_i$ 都是素数幂的情形。

令 $g=\gcd_i M_i$。因 $g$ 与 $10Y$ 互素，(1) 给出 $g\mid a_{it}$。置
$$
 B_i=M_i/g,\qquad b_i=a_{it}/g,\qquad
 L=\operatorname{lcm}_i B_i,\qquad X_i=L/B_i .
$$
这里 $b_t=0$，而 $b_1>\cdots>b_t$。取 $d=\gcd_i b_i$，令 $w_i=b_i/d$，则 $w_1>\cdots>w_t=0$，且这些整数的最大公因数为 1。由 (2)，存在有理数 $e\ne0$ 使
$$
 X_i=X_t+e w_i .
$$
因所有 $e w_i$ 均为整数，由贝祖等式得 $e$ 也是整数。设 $S=w_1$。有
$$
 S\le a_{1t}<K/100,\qquad w_i(S-w_i)<L/100 . \tag{4}
$$
事实上，(1) 给出 $100b_i<B_i$，故 $w_i X_i<L/100$。若 $e<0$，则 $X_i\ge S-w_i$。若 $e>0$，则 $X_1\ge S$，于是 $S^2<L/100$。两种情形都得到 (4)。

### 每个素数幂只允许两个余数

设 $p^h\parallel L$。因 $\gcd_i B_i=1$，可找到一项 $B_u$ 与 $p$ 互素，另一项 $B_v$ 被 $p^h$ 整除。于是 $X_u$ 被 $p^h$ 整除，$X_v$ 是单位。由第 2 节末尾的推论，$v_p(B_i)$ 只能取 $0,h$ 两值。这里 $p\le K<r_i$ 保证了推论的前提。

由 $X_v-X_u=e(w_v-w_u)$ 得 $p\nmid e$ 且 $p\nmid w_v-w_u$。又由
$$
 B_i r_i-B_j r_j=10Yd(w_i-w_j) \tag{5}
$$
在 $i=v,j=u$ 时的等式得 $p\nmid d$。现在 $p^h\mid B_i$ 的那些项由 (5) 全都满足 $w_i\equiv w_v\bmod p^h$。其余项全都满足 $p^h\mid X_i$，故 $w_i\equiv w_u\bmod p^h$。这就证明只有两种余数。

### 同一个乘积的下界和上界

考察整数
$$
 V=\prod_{i<j}(w_i-w_j),\qquad
 b=\left\lfloor\frac{(t-1)^2}4\right\rfloor,\qquad c=\lfloor t/2\rfloor.
$$
对 $p^h\parallel L$，把 $t$ 个下标按刚才的余数分为两类。类内配对总数最少发生在两类大小相差至多 1 时，算得至少有 $b$ 对。因此 $p^{hb}\mid V$，对所有 $p$ 合并得 $L^b\mid V$。

反过来，取当前最大的 $w_u$ 和最小的 $w_v$。对它们之间每个 $w_i$，把两个差配成一对，由 (4) 得
$$
 (w_u-w_i)(w_i-w_v)\le(S-w_i)w_i<L/100 .
$$
两端之间的差 $w_u-w_v$ 单独估计为至多 $S$。删去两端再重复，恰好有 $(t-2)+(t-4)+\cdots=b$ 对和 $c$ 个单独的差，每个因子恰好用一次。于是
$$
 L^b\le V<(L/100)^b S^c,\qquad S>100^{b/c}\ge10^{t-2}.
$$
再用 $S<K/100$ 得 $10^t<K$。加上最初删去的一项，总数至多是 $\ell(K)$。这就证明了结论二。

## 5. Lean 的验证范围

以下定理均在 `DecimalFixedPoint.Shared` 命名空间内。

* [SharedLine.lean](SharedLine.lean) 的 `reciprocal_line` 和 `aligned` 证明 (2)、(3)。[SharedThree.lean](SharedThree.lean) 的 `line_of_fixed` 直接从三个原题等式导出 (2)，条件写成 $M_i\le10^t,\ r_i\ge10^l,\ 3t\le l+3$，并要求第三个倒数第二素数大于 10。
* [SharedPowers.lean](SharedPowers.lean) 的 `no_power_line` 和 [SharedThree.lean](SharedThree.lean) 的 `no_three_powers` 排除三个素数幂。这里形式化的是第 2 节的素数幂结论。末尾关于一般 $p$ 进赋值的推论只给了纸面论证。
* [SharedCut.lean](SharedCut.lean) 的 `no_three` 证明 92 位门槛。[SharedFew.lean](SharedFew.lean) 的 `at_most_two` 把第 3 节的分解接回原题。它的表述为不存在三个严格递减的解。第 4 节的计数还没有形式化。
