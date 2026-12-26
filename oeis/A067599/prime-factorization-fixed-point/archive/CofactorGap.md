# 候选位数的间距超过前缀的位数

设 $m\ge2$，$A=a(m)$，$B=m-10$。只假设
$$
 10A<B\le100A,\qquad B\mid A10^{d+1}+1\quad\text{对某个整数 }d\ge1. \tag{1}
$$
这是[追加一个素数](Progression.md)得到的必要条件。下文允许任意多个不同素因数，不对整数商的素性作假设。所有 $\log$ 均以 10 为底，$\ell$ 表示十进制位数。

**定理。** 对任意 $\epsilon>0$，当 $h$ 充分大时，对满足 (1) 的所有前缀一致地有
$$
 \boxed{\gcd(B,10^h-1)\le \max(B,10^h-1)\,h^{-1/4+\epsilon}.} \tag{2}
$$

**推论。** 若 $b=\ell(B)\to\infty$，则
$$
 \boxed{\operatorname{ord}_{B}(10)\ge b+(1/4-o(1))\log b.} \tag{3}
$$
事实上由 (1) 知 $\gcd(B,10)=1$。取 $h=\operatorname{ord}_{B}(10)$，则 $10^h-1\ge B$，$h\ge b$。由 (2)，$10^h>B h^{1/4-\epsilon}$，取对数并用 $\log B\ge b-1$ 即得 (3)。任何两个不同的可行位数 $d$ 相差这个阶的倍数。

这是**间距**的下界，不给出第一个可行位数。在末尾有两个单次素因数且其余前缀乘积的位数相对倒数第二个素因数的位数趋于零时，另有更强的[超线性增长](LongPeriods.md)。以下是纸面证明，第 7 节列明 Lean 验证的范围。

## 1. 一个十进制分界

反设有任意大的 $h$ 和正整数 $f,u,V$ 使
$$
 B=uf,\qquad 10^h-1=Vf,\qquad U=\max(u,V)\le h^{1/4-\epsilon}.
$$
只需考虑 $0<\epsilon<1/100$。反例可以取 $f$ 为 (2) 左边的最大公因数。$u,V$ 都与 10 互素。记 $D=10V-u\ne0$，则
$$
 V m=u10^h+D,\qquad \log m=h+O(\log h).
$$

令 $j=1+(d\bmod h)$，$t=h-j$。因 $10^h\equiv1\bmod f$，有 $A10^j+1=fw$。由 $10A<uf$ 及 $j\ge1$ 得 $10w\le u10^j$。乘以 $V$ 可知 $10^j\mid V+w$，令 $k=(V+w)/10^j$。于是
$$
 0<10k\le V+u,\qquad A=k f-10^t,\qquad
 VA+k+V10^t=k10^h. \tag{4}
$$

对 $p\mid m$ 素数，设 $i=\ell(p)$，$x$ 是 $A$ 中该素数右边的总位数，包含它自己的指数。写
$$
 A=(P10^i+p)10^x+S,\qquad 0\le S<10^x .
$$
把各素数看成从右数的区间 $(x,x+i)$。这族开区间两两不交。分界 $t$ 至多落在一个区间内部。先看 $i+x\le h$。

* 若 $i+x\le t$，取 $c=(VS+k)/10^x$。
* 若 $t\le x$，取 $c=(VS+k+V10^t)/10^x$。

由 (4) 可知 $c$ 是正整数，且
$$
 Vp=a10^i-c,\qquad 1\le c\le 2V+k,\qquad 1\le a\le V+c. \tag{5}
$$
这里 $a$ 是整数系数，编码函数仍写作 $a(m)$。给定 $i,c$，因 $\gcd(V,10)=1$，至多有一个 $i$ 位数 $p$ 满足 (5)。所以每种宽度至多给出 $O(U)$ 个这样的素数。

由 (1)，$\ell(A)\le h+\ell(u)$。对于 $i+x>h$ 的至多 $O(\log h)$ 个素数，将 (4) 乘 $W=10^{\ell(u)}$，若没有跨过分界，同样得到
$$
 Fp=a10^i-c,\qquad F=WV,\qquad 1\le a,c\ll U^2 . \tag{6}
$$
对唯一可能的跨界素数 $q$，无论是否在最高几位，令 $l=\ell(q)$，$r=t-x$。由乘 $W$ 后的 (4) 得
$$
 Gq=b_0 10^l-G10^r-c_0,\qquad
 G=WV,\qquad 0<r<l,\qquad 1\le b_0,c_0\ll U^2 . \tag{7}
$$
这里 $c_0=W(VS+k)/10^x$。三个情形中的系数上界都来自 $S<10^x$ 及素数小于自身位值。以下称 (5)、(6) 中的素数为未跨界素数，(5) 中可取 $F=V$。

## 2. 需要控制哪些素数

记 $K=\omega(m)$。$\sum_{p\mid m} i\le\ell(A)=h+O(\log h)$。在 $\sqrt{h/U}$ 处把宽度分开，较小的一侧用每种宽度 $O(U)$ 个的界，较大的一侧用总位数界。加上第 1 节的例外，得
$$
 K\ll\sqrt{Uh}+\log h\ll h^{5/8}.
$$
写 $e_p$ 为指数。因 $m$ 与 10 互素，$p\ge3$。由 $\log m\le\ell(A)+3$，可得
$$
 \begin{aligned}
 \sum_{p\mid m}(e_p-1)\log p
 &\le K+3+\sum_{p\mid m}\ell(e_p)\\
 &\le 2K+3+\tfrac19\sum_{p\mid m}(e_p-1).
 \end{aligned}
$$
最后用 $\log 3>1/3$ 吸收右边的和。因此重复乘入的因子对 $\log m$ 的贡献是 $O(K)$。所有 $e_p\ge2$ 的素数，即使连第一份也算上，总贡献仍为 $O(K)$。

宽度小于 $h^{1/3}$ 的素数总宽度 $\ll U h^{2/3}+h^{1/3}\log h$。把
$$
 h^{1/3}\le i <100\sqrt{h\log h}
$$
称为中等宽度。接下来证明，所有中等宽度素数的总宽度也是 $o(h/\log h)$。只需统计 (5) 的单次素数，因 (6)、(7) 在这段中最多共 $O(\log h)$ 个。

## 3. 固定系数时的行列式估计

在中等宽度范围内选取 $I\le i<2I$，$h^{1/3}\le I\le100\sqrt{h\log h}$。固定 (5) 的 $a,c$。每个 $i$ 至多给出一个素数 $p_i$。令
$$
 \alpha=a/c,\quad \beta=-u/D,\quad
 X_i=\alpha10^i,\qquad Y=\beta10^h,\qquad
 n_i=\lfloor h/i\rfloor,\quad r_i=h-n_i i,\quad
 Z_i=Y X_i^{-n_i}=\beta\alpha^{-n_i}10^{r_i}.
$$
由 $X_i=1+Vp_i/c$ 和 $Y=1-Vm/D$ 得
$$
 X_i\equiv Z_i\equiv1\pmod{p_i}.
$$
所有参与这些有理数的分子分母的基数 $10,a,c,u,D$ 都比 $p_i$ 的绝对值小且非零，故这些同余有定义。

**引理。** 对每个固定的 $\delta>0$，这些 $i$ 的个数为 $O_\delta(J^2 h^\delta)$，其中
$$
 J=10000\left\lceil 1+\frac{h\log h}{I^2}\right\rceil .
$$

**第一步，按余数和位数分组。** 取 $b_1=1000$。把 $i$ 按长度 $I/(10^6J)$ 分段，把 $r_i$ 按长度 $I/10^6$ 分段。共有 $O(J)$ 组。组内选一个下标 $s$。对同组 $i$ 有
$$
 |n_i-n_s|\le1+\frac{h}{I^2}|i-s|
 \le1+\frac{I}{10^{10}\log h}. \tag{8}
$$

**第二步，每组落在同一条代数曲线上。** 取 $N=(J+1)(b_1+1)$ 个单项式 $X^\lambda Z^\mu$，其中 $0\le\lambda\le J,\,0\le\mu\le b_1$。取 $(1,1)$ 的取值行为第一行，其余行任选同组 $N-1$ 个不同点 $(X_i,Z_i)$ 的取值。若点不足 $N-1$ 个，组内点数已为 $O(J)$。

每一列先除以相应单项式在 $(X_s,Z_s)$ 的值。令 $\Delta i=i-s,\ \Delta n=n_i-n_s,\ \Delta r=r_i-r_s$。对应点的行现在由
$$
 10^{\lambda\Delta i+\mu\Delta r}(c/a)^{\mu\Delta n}
$$
组成。该行乘
$$
 10^{J|\Delta i|+b_1|\Delta r|}(ac)^{b_1|\Delta n|}
$$
即可清除所有分母。由 (8) 和 $\log a,\log c\le\log h$，每个整数元素的绝对值小于 $10^{I/10}$。具体地，对数上界可取
$$
 2J|\Delta i|+2b_1|\Delta r|+3b_1|\Delta n|\log h < I/10 .
$$
第一行现在由 $X_s^{-\lambda} Z_s^{-\mu}$ 组成。将它乘以
$$
 10^{Js+b_1 r_s}a^{J} u^{b_1} c^{b_1 n_s}
$$
即可清除分母。所得各项绝对值的对数至多
$$
 2(J+b_1)I+(J+b_1+b_1 n_s)\log h <20 J I
$$
对充分大的 $h$ 成立，这里用 $n_s\le h/I$ 及 $J$ 的定义。

上述列和行的缩放因子在每个 $p_i$ 处都是单位。模 $p_i$ 后，第 $i$ 个点的行与第一行成比例。因此这个整数行列式被所选 $N-1$ 个不同素数的乘积整除，但它的绝对值至多
$$
 N!\,10^{(N-1)I/10+20JI}<10^{(N-1)(I-1)}\le\prod p_i .
$$
其中 $\log N=O(\log h)=o(I)$，且 $N>1000J$。所以行列式为零。若所有点与第一行能张成整个空间，非零的第一行可扩充成一组基，矛盾。因此存在一个非零有理系数多项式 $P(X,Z)$，两个次数分别不超过 $J,b_1$，在全组的点上为零。


**第三步，利用 2 进赋值计数。** 设 $\nu=\nu_2$，$x=i+\nu(\alpha)$。因 $u,D$ 都是奇数，
$$
 \nu(X_i)=x,\qquad \nu(Z_i)=h-n_i x.
$$
对多项式中每个实际出现的 $Z$ 次数 $\mu$，记 $C_{\lambda\mu}$ 为系数，仅考虑非零项。函数
$$
 \min_{\lambda}\{\nu(C_{\lambda\mu})+\lambda x\}
$$
是分段线性的，随着 $x$ 增大，取到最小值的斜率只能下降，所以至多有 $J$ 个分界点。所有 $\mu$ 合起来，除去 $O(J)$ 个可能落在分界点上的下标，剩余的 $x$ 分成 $O(J)$ 个区间。在每个区间中，对每个 $\mu$，最小项对应的 $\lambda$ 唯一且固定。

各项之和为零时，最低的 2 进赋值至少出现两次。于是有两个不同的 $\mu,\mu'$ 及对应的 $\lambda,\lambda'$ 使
$$
 ((\mu-\mu')n_i-(\lambda-\lambda'))x
 =(\mu-\mu')h+\nu(C_{\lambda\mu}/C_{\lambda'\mu'}). \tag{9}
$$
右侧是与 $i$ 无关的整数。因 $I\gg h^{1/3}$ 和 $I\ll\sqrt{h\log h}$，$n_i/J\to\infty$，$x\asymp I$。所以一旦 (9) 有解，右侧非零且由左侧可知其绝对值为 $O(h)$，不需要先估计多项式的系数。

每对 $\mu,\mu'$ 由此给出 $O_\delta(h^\delta)$ 个可能的正因数 $x$。所用的因数个数界 $\tau(N)\ll_\delta N^\delta$ 可直接从素因数分解得到。大素数满足 $e+1\le 2^e\le p^{\delta e}$，有限多个较小素数各自取 $\sup_e(e+1)p^{-\delta e}$ 即可。$\mu$ 的选择数有常数界，所以每组有 $O_\delta(J h^\delta)$ 个下标。乘以组数即得引理。

## 4. 相邻素数限制了系数对的个数

取 $\delta=\epsilon/8$。直接对 $O(U^2)$ 对 $(a,c)$ 使用上节引理，在较小的 $I$ 处损失太多。这里还要利用编码里指数 1 所处的位置。

记
$$
 H=Vh^\delta I^2/h .
$$
若 $H\ge V$，则 $J\ll h^\delta\log h$，直接用引理已得到 $O(U^2 h^{3\delta}\log^2 h)$ 个素数。以下设 $H<V$。

把 (5) 中宽度在本段内、指数为 1 的素数，按其在原始编码中的位置分成若干连续段。每段宽度 $i$ 相同、位于分界 $t$ 同一侧，并且中间不能跳过任何块。这样的段共 $O(I)$ 个。理由是宽度不下降，宽度在本段内的重复素因数至多 $O(K/I)$ 个，还要扣除 (6)、(7) 的 $O(\log h)$ 个位置和一个分界。因 $K\ll h^{5/8}$ 且 $I\ge h^{1/3}$，总数是 $O(I)$。

给同一段的素数按顺序标下标 $l$。因 $c_l\ll U<10^i$ 对充分大的 $h$ 成立，(5) 给出 $1\le a_l\le V$。对于相邻两个素数，第一块后紧跟指数 1。两处使用 (4) 的相同偏移量 $k$ 或 $k+V10^t$，代入后缀即得
$$
 10 c_l=V+a_{l+1},\qquad
 a_{l+1}\equiv10^{i+1}a_l\pmod V. \tag{10}
$$
具体地，若第二个素数后有 $y$ 位，第一处的后缀长为 $1+i+y$，后缀值为 $(10^i+p_{l+1})10^y+S_{l+1}$。乘 $V$ 并加上共同偏移量即可约掉 $10^{i+y}$。由 $c_l\le V/5$ 和 $p_{l+1}>p_l$，得 $a_{l+1}>a_l$。

每段暂时略去最后两个位置，以及接下来两次增量中任何一次大于 $H$ 的位置。每段增量之和至多为 $V$，故略去的总宽度
$$
 \ll I^2(1+V/H)\ll h^{1-\delta}.
$$
在余下的位置，记 $s=a_{l+1}-a_l$，$z=a_{l+2}-a_{l+1}$。两者都是不超过 $H$ 的正整数。将 (10) 连用两次，得 $a_l a_{l+2}\equiv a_{l+1}^2\bmod V$，即
$$
 a_l(z-s)\equiv s^2\pmod V . \tag{11}
$$

* 当 $z\ne s$，给定 $s,z$ 后，(11) 至多给出 $\gcd(z-s,V)$ 个 $a_l$。合计至多 $2H\sum_{1\le d\le H}\gcd(d,V)\le2H^2\tau(V)$。最后一步将每个公因数放宽为全部共同因数之和，再交换求和次序。
* 当 $z=s$，必须有 $V\mid s^2$。所以 $s$ 是 $\prod_{p^e\parallel V}p^{\lceil e/2\rceil}\ge\sqrt V$ 的倍数。若 $H<\sqrt V$ 则无解，否则至多 $H/\sqrt V$ 种 $s$，乘以 $V$ 种 $a_l$ 也至多 $H^2$。

由 (10)，$a_l,s$ 决定 $c_l$。故只需考虑 $O_\delta(H^2 h^\delta)$ 对系数。上节引理给出余下素数个数
$$
 \ll_\delta H^2 J^2 h^{2\delta}
 \ll_\delta U^2 h^{4\delta}\log^2 h.
$$
在这一步用了 $H<V$ 以及 $J\ll h\log h/I^2$。此界也覆盖 $H\ge V$ 的计数。乘以最大宽度 $100\sqrt{h\log h}$，再对 $O(\log h)$ 个按倍数 2 划分的区间求和，连同略去的宽度，总和为
$$
 O_\epsilon\left(h^{1-\delta}\log h
        +h^{1-2\epsilon+4\delta}(\log h)^{7/2}\right)=o(h/\log h).
$$


## 5. 极长的未跨界素数至多一个

称 $i\ge100\sqrt{h\log h}$ 的素数为极长素数。对这样的未跨界素数 $p$，写
$$
 Fp=a10^i-c,\qquad X=\frac{a10^i}{c},\qquad
 Y=-\frac{u10^h}{D}.
$$
由 (5)、(6) 有 $a,c,F\ll U^2$，且 $X,Y\equiv1\bmod p$。$X>1$。对非零有理数 $x$，记 $\mathcal H(x)$ 为最简分数中分子与分母的绝对值的较大者。乘积的高度不超过各高度的乘积，$\mathcal H(x^s)=\mathcal H(x)^{|s|}$ 对整数 $s$ 成立。若 $x\equiv1\bmod p$ 且 $2\mathcal H(x)<p$，则 $x=1$。

把 $0,h/i,2h/i,\ldots,5h/i$ 的小数部分放进 5 个等长区间。取同区间中的两个，相减并约去公因数，得到互素正整数 $s,v$ 满足
$$
 1\le v\le5,\qquad |si-vh|\le i/5 .
$$
这里 $i\le h+O(\log h)$ 确保 $s>0$。因 $\max(a,c,u,|D|)<h$ 对充分大的 $h$ 成立，
$$
 \log\mathcal H(X^s/Y^v)\le i/5+(5h/i+6)\log h<i/2.
$$
故 $X^s=Y^v$。取整数 $e,g$ 使 $es+gv=1$，则 $Z=Y^e X^g$ 满足 $Z^v=X,\ Z^s=Y$ 且 $Z\equiv1\bmod p$。若 $v\ge2$，则 $\log\mathcal H(Z)\le(i+\log h)/2$，所以 $Z=1$，矛盾。于是
$$
 Y=X^s,\qquad D<0. \tag{12}
$$
$u/(u-10V)>1$ 是一个分子分母均与 10 互素的有理数，故有某个素数 $\ell\nmid10$ 在其分解中指数非零。取 $\ell$ 进赋值得 $s\le|\nu_\ell(u/(u-10V))|\ll\log h$。取实对数又得
$$
 i=h/s+O(\log h). \tag{13}
$$

还要排除同一个 $Y$ 对应两个不同的极长素数。若 $X$ 是有理数的 $g$ 次幂，$2\le g\ll\log h$，写 $X=(L/R)^g$，其中 $L>R\ge1$ 互素。于是
$$
 L^g-R^g=(L-R)(L^{g-1}+\cdots+R^{g-1})\mid Fp.
$$
这是因为 $X-1=Fp/c$。而 $L/R=X^{1/g}\ge10^{(i-\log h)/g}$，所以两个因数都大于 $F$，从而都必须被 $p$ 整除。但 $p>F$，$Fp$ 只含一次 $p$，矛盾。

若 $X_1^{s_1}=X_2^{s_2}$，两边均为正。约去指数公因数后，若约化指数不同，则由唯一分解，至少一个 $X_i$ 是上述真幂。因而 $s_1=s_2$ 且 $X_1=X_2$。这给出 $F_1p_1c_2=F_2p_2c_1$，而 $p_1>F_2 c_1$，故 $p_1=p_2$。

## 6. 一项或两项都不可能

去掉每个极长素数的一份，剩余乘积记作 $M$。第 2 至 4 节证明
$$
 \log M=o(h/\log h).
$$
因 $\log m=h+O(\log h)$，至少有一个极长素数。第 1、5 节说明至多有两个。

这里用一个简单的整除界。若正整数 $C$ 和非负整数 $E$ 满足 $10^z\mid C+E10^r$，则
$$
 10^z\le C(E+1). \tag{14}
$$
确实，$r\ge z$ 时有 $10^z\mid C$，否则 $10^r\mid C$，于是 $C+E10^r\le C(E+1)$。

**只有一个。** 设 $m=Mp$。此时 $i=\ell(p)=h+o(h)$，故 $p$ 是最大素因数且仅出现一次。$M=1$ 会违反 $10A<B$，所以 $A=10a(M)10^i+10p+1$。由 $A+10^t=k f$ 和 $Mp=uf+10$ 得 $Mk>10u$。消去 $p$，得
$$
 (Mk-10u)10^h=10MV a(M)10^i+MV10^t+100V+MV+(Mk-10u).
$$
模 $10^{\min(h,i)}$ 应用 (14)，可得
$$
 10^{\min(h,i)}\le (100V+MV+Mk-10u)(MV+1).
$$
右侧对数是 $o(h/\log h)$，矛盾。

**恰有两个。** 设 $m=Mpq$，其中 $p$ 未跨界，$q$ 跨界。由 (12)，$D'=u-10V>0$。若 $s=1$，则 (13) 给出 $i=h+O(\log h)$，余下素数最多 $O(\log h)$ 位，与 $q$ 极长矛盾。所以 $s\ge2$，由 (13) 及 $\log M$ 的界知
$$
 i\gg h/\log h,\qquad l=\ell(q)\ge h/2-o(h).
$$
由 $VMpq+D'=u10^h$ 和
$$
 Fp=a10^i-c,\qquad Gq=b_0 10^l-G10^r-c_0
$$
可知，模 $10^{\min(h,i,l)}$ 有
$$
 D'FG+VMc\,c_0+VMcG\,10^r\equiv0 .
$$
这三项全为正。再次用 (14)，得到
$$
 10^{\min(h,i,l)}\le (D'FG+VMc\,c_0)(VMcG+1).
$$
右侧对数仍是 $o(h/\log h)$，矛盾。这就证明了 (2)。

## 7. 形式验证的范围

以下是有限整数命题，均可独立于渐近估计检查。

| 文件 | 已形式化的步骤 |
|---|---|
| [PeriodCode.lean](PeriodCode.lean) | 由原始编码定位任意一个素数，并证明 (4) 及 $Vm+u=u10^h+10V$ |
| [CutPosition.lean](CutPosition.lean) | 未跨界、越过最高位和跨界时的整数表示 |
| [PeriodJump.lean](PeriodJump.lean) | 相邻块关系、(11)、(14) 及只有一个极长素数时的整除界 |
| [PeriodDet.lean](PeriodDet.lean) | 一行与参考行模给定整数成比例时的整除性，以及利用互素模数和逐行大小界使行列式为零 |
| [PeriodEnds.lean](PeriodEnds.lean) | 两个极长素数时最后使用的整除界 |

矩阵的具体构造与估值、系数对计数、大素数幂关系及整体渐近论证在本文中给出。Lean 验证未覆盖整个定理。可在 [Lean 环境](README.md#复验)下分别运行 `python3 verify_lean.py PeriodEnds` 和 `python3 verify_lean.py PeriodDet`。

