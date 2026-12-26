# 从梅森素数等指定末尾反推前缀

若 $q=2^u-1$ 是不动点 $n$ 的最大素因数，记 $m=n/q$。则对任意 $\epsilon>0$，只要 $q$ 充分大，就有
$$
 \boxed{\qquad m>q^{1-\epsilon},\qquad n>q^{2-\epsilon}.\qquad} \tag{1}
$$
同样适用于 $q=2^u+1$，以及 $q=h\,2^u3^v5^w\pm1$，其中 $h$ 是固定正整数。其他素因数的个数和指数不限。更强的是，若 $n\le q^D$，$D$ 是任意固定常数，那么从 $m-10$ 中去掉任意事先固定的有限个素数及其全部幂次，剩下的部分仍大于 $q^{1-\epsilon}$。

证明使用子空间定理，不提供 (1) 中充分大的具体起点。本页是纸面证明。它并未排除 $m$ 与 $q$ 相近或大得多的情形。

## 1. 一个与编码无关的同余定理

给定一个含 2 和 5 的有限素数集合 $S$。对非零整数 $u$，记
$$
 [u]_{\rm out}=\prod_{p\notin S}p^{v_p(|u|)} .
$$
记 $d=\ell(Q),\ Z=10^{d+1}$。固定 $D\ge1,\ 0<\epsilon<1$，取 $\delta=\epsilon^2/32$。

**定理。** 对所有充分大的正整数 $Q$，设正整数 $B$ 满足
$$
 B\le Q^D,\qquad [B]_{\rm out}\le Q^{1-\epsilon},\qquad BQ\equiv1\bmod Z .
$$
那么对任何正整数 $c$ 和非零整数 $b$，均有
$$
 \boxed{\quad
 \max\{c,|b|,[cQ-b]_{\rm out}\}\le Q^\delta
 \quad\Longrightarrow\quad bB=c .
 \quad} \tag{2}
$$
若 $cQ=b$ 则大小要求自动不满足。起点只依赖 $S,D,\epsilon$。

尤其对 $B>1$，取 $c=1,\ b=\pm1$ 得
$$
 [Q-1]_{\rm out}>Q^\delta,\qquad [Q+1]_{\rm out}>Q^\delta . \tag{3}
$$
(3) 没有保证单个素因数大于 $Q^\delta$，乘积中可以有很多因子。

**对不动点的应用。** 若最大素因数 $q$ 的指数至少为 2，$m\ge q$。而且当 $n\le q^D$ 时，只要 $q$ 足够大，这种重复不可能发生。事实上，不同素因数的个数 $r$ 满足 $r!\le n$，故 $r=O_D(\log q/\log\log q)$。由[长度估计](Length.lean)，重复块合计至多 $120+10r$ 位，放不下 $q$。

若 $q$ 只出现一次，由[末素数方程](Progression.md)得 $B=m-10>10a(m)>1$，$Bq\equiv1\bmod10^{\ell(q)+1}$。当 $q$ 有开头所列的形式时，在 $S$ 中加入 2、3、5，$[q-1]_{\rm out}$ 和 $[q+1]_{\rm out}$ 中有一个不超过 $h$，由 (3) 知 $n\le q^D$ 时 $[B]_{\rm out}>q^{1-\epsilon}$。取 $D=2$，其余的 $n>q^2$ 自动满足 (1)。

更一般地，若 $q$ 只出现一次，$n\le q^D$，并且
$$
 cq=a\,s+b,\qquad \text{$s$ 的素因数都在 $S$ 中},\qquad
 \max\{a,c,|b|\}\le q^\delta,\qquad a,c>0,\ b\ne0 ,
$$
则 $[m-10]_{\rm out}>q^{1-\epsilon}$ 或 $m=10+c/b$。后一例外有明确来源。原来的候选方程本身正是 $c=B,\ b=1,\ a=a(m),\ s=10^{\ell(q)+1}$。

## 2. 把同一条同余用在很多个坐标上

用 [Schlickewei 子空间定理，见 Bilu 综述定理 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)。对实处和 $S$ 中每个素数分别选定 $r$ 个线性无关的有理系数线性型。若在非零整数向量 $\mathbf x\in\mathbb Z^r$ 上所有这些线性型的相应绝对值之积小于 $\|\mathbf x\|_\infty^{-\eta}$，$\eta>0$ 固定，则这批向量落在有限多个真有理线性子空间内。有限处用 $|p|_p=1/p$。

反设有 $Q\to\infty$ 的反例。令
$$
 U=cQ-b,\quad A_0=(BQ-1)/Z,\quad N+1=\lceil 2/\epsilon\rceil,\quad
 H=\max\{c,|b|,[U]_{\rm out}\}.
$$
没有要求 $A_0$ 是某个编码。采用 $2N+1$ 个整数坐标
$$
 D_i=c\, b^{N-i} U^i\quad(0\le i<N),\qquad
 F_i=bB\, b^{N-i} U^i\quad(0\le i\le N).
$$
只用原坐标时，实处和 $S$ 各处的乘积等于所有坐标的 $[\,\cdot\,]_{\rm out}$ 相乘，至多为
$$
 [B]_{\rm out}^{N+1}H^{2(N+1)^2}.
$$
这是因为每个 $D_i$ 的外部部分至多 $H^{N+1}$，每个 $F_i$ 的至多 $[B]_{\rm out} H^{N+1}$。

现在只在 2 和 5 两处，把 $F_i$ 对应的坐标线性型换成
$$
 F_{i+1}+F_i-D_i
  =c\,b^{N-i}U^i(BQ-1)=c\,b^{N-i}U^i A_0 Z,\qquad 0\le i<N .
$$
保留全部 $D_i$ 和 $F_N$，从 $F_N$ 倒推可恢复全部坐标。所用线性型完全固定，系数不依赖 $b,c,B$。因 $(B,10)=1$，每个 $i$ 的两处合计把乘积乘上
$$
 \prod_{p\in\{2,5\}}\left|\frac{c A_0 Z}{b B}\right|_p\le \frac{|b|}{Z}.
$$
总乘积于是至多为
$$
 [B]_{\rm out}^{N+1}H^{2(N+1)^2+N} Z^{-N}
 \le Q^{1-(N+1)\epsilon+\delta(2(N+1)^2+N)}
 \le Q^{-11/32}.
$$
最后用了 $2/\epsilon\le N+1\le3/\epsilon$。每个坐标的大小为 $Q^{O_{\epsilon,D}(1)}$，故能用子空间定理。

## 3. 真子空间迫使一个多项式恒等式

在一个无穷子列上存在同一条非平凡的有理线性关系。除以 $c b^N$，写
$$
 x=U/b,\qquad y=b B/c,
$$
即有两个不全为零的固定有理系数多项式 $P,R$ 满足
$$
 P(x)+yR(x)=0,\qquad \deg P\le N-1,\quad \deg R\le N .
$$
由 $|x|\ge Q^{1-\delta}-1$，两个多项式都不能恒为零。对 $-P/R$ 作多项式除法，得有理系数多项式 $f$，次数至多为 $N-1$，满足
$$
 y=f(x)+O(1/|x|).
$$
左边的分母至多 $c$，右边 $f(x)$ 的分母至多 $C_f|b|^{N-1}$，其中 $C_f$ 清除 $f$ 所有系数的分母。两者不同则相差至少 $C_f^{-1}Q^{-N\delta}$。因 $(N+1)\delta<1$，最终必须有 $y=f(x)$，$f$ 非零。记 $r=\deg f$。

## 4. 为什么只能是常数 1

对次数至多为 $s$ 且常数项非零的固定多项式 $g$，取整数坐标
$$
 b^s,\ b^{s-1}U,\ \ldots,\ U^s .
$$
在任意一组指定的有限处 $T\subset S$，用 $b^s g(x)$ 替代第一坐标。因常数项非零，这是可逆线性变换。总乘积至多
$$
 H^{s(s+1)}\prod_{p\in T}|g(x)|_p. \tag{4}
$$
若 (4) 沿无穷子列小于 $Q^{-\eta}$，$\eta>0$ 固定，则子空间定理迫使 $x$ 在另一无穷子列上满足同一个非零多项式，这与 $|x|\to\infty$ 矛盾。

若 $f(0)\ne1$，取 $g(X)=(1+X)f(X)-1,\ s=r+1\le N,\ T=\{2,5\}$。此时 $g(x)=BQ-1$，故 (4) 至多 $Q^{\delta N(N+1)-1}$，矛盾。因此 $f(0)=1$。

若 $r\ge1$，取 $g=f,\ s=r,\ T=S$。这时
$$
 \prod_{p\in S}|f(x)|_p=\prod_{p\in S}|bB/c|_p
 \le c[B]_{\rm out}/B,\qquad
 B=c|f(x)|/|b|\gg_f Q^{r(1-\delta)-\delta}.
$$
故 (4) 至多为
$$
 O_f\left(Q^{1-r-\epsilon+(r^2+2r+2)\delta}\right).
$$
$r=1$ 时指数为 $-\epsilon+5\delta<0$，$r\ge2$ 时用 $r+1\le N<2/\epsilon$ 可知指数也严格为负。矛盾，所以 $f=1$，即 $bB=c$。这证明了 (2)。

## 5. 两边可以同时有多少部分只由指定素数组成

同一个证明可以给出一族更精确的不等式。现在让 $b,c$ 只满足 $c>0,\ b\ne0,\ c,|b|=Q^{o(1)}$。保留 $BQ\equiv1\bmod Z,\ 1\le B\le Q^D$，假定 $bB\ne c$。令
$$
 \alpha_Q=\frac{\log[cQ-b]_{\rm out}}{\log Q},\qquad
 \gamma_Q=\frac{\log[B]_{\rm out}}{\log Q}.
$$
那么任意固定整数 $N\ge1$ 都有
$$
 \boxed{\qquad N^2\alpha_Q+(N+1)\gamma_Q\ge N-o(1).\qquad} \tag{5}
$$

例如 $N=1$ 就给出
$$
 [cQ-b]_{\rm out}\,[B]_{\rm out}^{\,2}\ge Q^{1-o(1)}.
$$
这对固定 $B>1$、$b=\pm1,\ c=1$ 意味着 $Q\pm1$ 中来自 $S$ 的完整素数幂合计只贡献 $o(\log Q)$ 的对数。反过来，当 $[cQ-b]_{\rm out}=Q^{o(1)}$ 时，令 $N$ 充分大，(5) 给出 $[B]_{\rm out}\ge Q^{1-o(1)}$。

为证明 (5)，若有反例子列，进一步取子列使 $\alpha_Q,\gamma_Q$ 趋于 $\alpha,\gamma$。取最小的 $N$ 使 $N^2\alpha+(N+1)\gamma<N$。若 $N=1$ 则 $\alpha<1$。若 $N\ge2$，与 $N-1$ 的不等式比较得到
$$
 \frac{(N-1)-(N-1)^2\alpha}{N}
   <\frac{N-N^2\alpha}{N+1},\qquad
 \alpha<\frac1{N^2+N-1} . \tag{6}
$$
在第 2 节的坐标里，$U$ 的次数之和正好是
$\sum_{i<N}i+\sum_{i\le N}i=N^2$。这次保留这部分，并把 $b,c$ 的全部固定次幂记入 $Q^{o(1)}$，故变换后的乘积至多
$$
 Q^{N^2\alpha+(N+1)\gamma-N+o(1)} .
$$
于是第 3 节原样给出 $y=f(x)$，$r=\deg f\le N-1$。第 4 节的 (4) 中用 $Q^{s(s+1)\alpha/2+o(1)}$ 代替 $H^{s(s+1)}$，因为此处 $U$ 的次数之和是 $s(s+1)/2$。

若 $f(0)\ne1$，仍取 $g(X)=(1+X)f(X)-1$。由 $\alpha N(N+1)/2<1$ 得到矛盾。若 $r\ge1$，则 $N\ge2$。取 $g=f$，从 $B=Q^{r+o(1)}$ 得乘积至多
$$
 Q^{\alpha r(r+1)/2+\gamma-r+o(1)}.
$$
$r\ge2$ 时由 (6) 和 $\gamma<1$ 得指数最终为负。$r=1$ 时由 (6) 得 $\alpha<1/(N+1)$，且 $\gamma<N/(N+1)$，仍然为负。这又迫使 $f=1$，与 $bB\ne c$ 矛盾。

## 6. 一个大因子也有同样的限制，只有奇次幂例外

在这一节令 $W$ 为任意趋于无穷的正整数，不要求是 10 的幂。固定 $0<\epsilon<1$，置 $\kappa=\epsilon^2/256$。假设
$$
 [W]_{\rm out}\le W^\kappa,\qquad V\mid W+1,\qquad V\ge W^\epsilon .
$$
若 $c>0,\ b\ne0$ 是整数，且
$$
 H=\max\{c,|b|,[cV-b]_{\rm out}\}\le W^\kappa ,
$$
那么对充分大的 $W$，必有
$$
 \boxed{\quad b>0,\qquad u=\frac{cV-b}{b}\in\mathbb N,\qquad
          W=u^r,\quad r\ge1\text{ 为奇数}.\quad} \tag{7}
$$
给出幂次的底数也被确定下来。举例说，$W=A10^D$，$A=37$ 或 $74$。令 $S$ 包含 2、5、37。这时 $v_{37}(W)=1$ 强制 $r=1$。取 $c=1,\ b=\pm1$，则 (7) 只允许 $V=W+1$。所以对于 $W+1$ 的每个**真因子** $V\ge W^\epsilon$，有
$$
 [V-1]_{\rm out},\ [V+1]_{\rm out}>W^\kappa .
$$
这包括原题中两族商里的所有这么大的因子。针对这两族，还有[利用成对因子的更强估计](PairedFactors.md)。

为证 (7)，若有无穷多个反例，在第 2 节的构造中改取
$$
 Q=V,\quad B=(W+1)/V,\quad U=cV-b,\quad N+1=\lceil4/\epsilon\rceil.
$$
对于 $p\in S$ 中整除 $W$ 的那些素数，替换同样的线性型。沿子列可固定这组素数，这些素数都不整除 $B$。因为 $BQ-1=W$，每次替换的乘积因子至多为 $H[W]_{\rm out}/W$。故总乘积至多
$$
 (2 W^{1-\epsilon})^{N+1} H^{2(N+1)^2}\left(W^{2\kappa-1}\right)^N .
$$
由于 $4/\epsilon\le N+1\le5/\epsilon$，$W$ 的指数小于 $-2$。仍然得到第 3 节的 $y=f(x)$，其中 $x=U/b$ 满足 $|x|\ge W^{\epsilon-\kappa}-1$。多项式除法的误差小于可能的非零差，因为 $(N+1)\kappa<\epsilon$。

写
$$
 G(X)=(1+X)f(X)-1=X^j g(X),\qquad g(0)\ne0,\qquad s=\deg g .
$$
$G(x)=W$，$j+s\le N$。若 $s\ge1$，取固定正整数 $M$ 清除 $g$ 的系数分母，则 $M b^s g(x)$ 是整数且
$$
 U^j M b^s g(x)=M b^{s+j} W .
$$
于是 $[M b^s g(x)]_{\rm out}\le M W^{(s+j+1)\kappa}$。由乘积公式及 $|g(x)|\gg_g W^{s(\epsilon-\kappa)}$ 得
$$
 \prod_{p\in S}|g(x)|_p
 \ll_g W^{(s+j+1)\kappa-s(\epsilon-\kappa)} .
$$
代入 (4)，$W$ 的指数至多
$$
 \kappa(s^2+2s+N+1)-s\epsilon
 \le s\big((2N+3)\kappa-\epsilon\big)<0 ,
$$
矛盾。因此 $g$ 是常数。由 $G(-1)=-1$ 得 $G(X)=-(-X)^j$，$W\to\infty$ 排除 $j=0$。大 $V$ 时 $U>0$，$W>0$ 又迫使 $j$ 为奇数且 $x>0$。有理数的正整数次幂为整数时其本身也是整数，得到 (7)。
