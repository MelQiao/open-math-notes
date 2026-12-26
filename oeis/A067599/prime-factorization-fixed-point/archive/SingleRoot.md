# 判别式分裂时，前缀的素因数必须分到两边

设 $n=Mrq$ 为不动点，$M\ge2$，$r<q$ 是最大的两个素因数，各出现一次。记
$$
 k=\ell(r),\qquad t=\ell(q),\qquad g=t-k,\qquad R=10^k,\quad Q=10^t,\quad A=a(M).
$$

**结论。** 对正整数 $u,w$、整数 $v$，只要 $\gcd(M,w)=1$，就有下列两条界。

* 若 $wq=uQ+v$，则 $\displaystyle R\le20\big(M\max(u,|v|)\big)^2$。
* 若 $wr=uR+v$，则 $\displaystyle R<11\cdot10^g\big((M+10)\max(u,|v|,w)\big)^2$。

例如 $q=h10^d+b_0$，其中 $h\ge1$，$0\le d\le t$，$b_0$ 可正可负。取 $w=10^{t-d},u=h,v=wb_0$。由于 $M$ 与 10 互素，第一条直接给出
$$
 k\le 2\big(\ell(M)+\max(\ell(h),\,t-d+\ell(|b_0|))\big)+1.
$$
该界允许 $M$ 有任意多个素因数，也允许 $q$ 中间有任意长的一串 0 或 9。与[从首位开始重复](LastHeight.md#3-为什么从第一位开始可以去掉平方例外)的区别在于，这次分母 $w$ 可以含有因子 2 或 5。

[NormDigits.lean](NormDigits.lean) 从 DeepMind 定义证明了两条界，**各保留一个精确定义的例外** `NormWheel.Exception g`。第 3 节用 Matveev 定理和整数证书排除全部例外。这一节尚未在 Lean 中形式化。整篇论证无须猜想。

## 1. 两个根的和与积

由[末两项的方程](Progression.md)，$M>100A+100>2200$，$\gcd(M,10)=1$。以下先只用
$$
 M>2200,\quad 0<100A<M,\quad\gcd(M,10)=1 .
$$
令 $j=\lfloor g/2\rfloor,\ z=10^{g\bmod 2},\ T=10^j$。[判别式为有理数平方](SplitDistance.md)等价于存在正整数 $x,y$ 满足
$$
 x+y=zT(M+100),\qquad xy=zM^2 A. \tag{1}
$$
事实上，首一二次方程的判别式是该有理数乘 $(zT)^2$，有理根必为整数。

**引理。** 在 (1) 中 $M^2$ 既不整除 $x$ 也不整除 $y$。由于 $\gcd(x+y,M)=1$，每个 $p^e\parallel M$ 的平方必完整落在一个根上。因此两个根都必须分到至少一个这样的平方。

不妨反设 $M^2\mid x$。当 $z=10$ 时，和与积都被 2 或 5 整除，对两素数分别考虑可知 $10\mid x,\ 10\mid y$。于是对两种 $z$ 都可写成
$$
 x=zM^2 a,\qquad y=zb,\qquad zab=A,\qquad M^2 a+b=T(M+100).
$$
其中 $a,b$ 是正整数。由 $T>M^2/(M+100)>100$ 得 $j\ge3$。定义 $c=T-(M-100)a$，则
$$
 c(M+100)=10000a+b,\qquad cM^2-bM+100b=10^{j+4}. \tag{2}
$$
尤其 $c\ge1$。由 $100ab<M$ 和 $M+100\le10000a+b$ 得 $(100a-1)(b-100)<0$，故 $b<100$。再用
$$
 bc(M+100)=10000ab+b^2<100(M+100)
$$
得 $bc\le100$。由 (2) 模 100 知 $cM\equiv b\bmod 100$，即 $\gcd(b,100)=\gcd(c,100)$。令 $S=2cM-b>0$，必须有
$$
 S^2=4c\cdot10^{j+4}-b(400c-b). \tag{3}
$$
这一步将任意大的 $A,M$ 从右边消掉，只留下 152 对正整数 $(b,c)$ 与一个指数。见 [NormRoot.lean](NormRoot.lean) 和 [NormEquation.lean](NormEquation.lean)。

## 2. 一个与前缀大小无关的指数下界

用 $N=j+2$，所以 $N\ge5$。对 (3) 用以下必要条件。若 $p$ 是满足 $10^H\equiv1\bmod p$ 的奇素数，(3) 的右边模 $p$ 只依赖 $N\bmod H$。将它的 $(p-1)/2$ 次幂模 $p$，结果必须为 0 或 1。

从 $H=1$ 开始，每次将 $H$ 乘上下列序列中的下一项 $m$：
$$
 2,3,2,5,2,3,7,2,11,13,17,19,23,29,31,37,41,43,47,53,59 .
$$
每轮只需对上一轮的每个 $(b,c,r)$ 检查 $r+lH,\ 0\le l<m$，使用新模数 $mH$ 下的素数。归纳可知真解所在的类不会被删掉。

* [NormWheel.lean](NormWheel.lean)、[NormLift.lean](NormLift.lean) 证明判据和归纳步骤。
* [NormSeed.lean](NormSeed.lean) 算到 $H=5040$，剩下 88 个三元组，全满足 $0\le r\le4$。
* [NormClimb.lean](NormClimb.lean) 使用每一轮列出的具体素数，证明随后每次都只有 $l=0$ 可能通过。[NormGate.lean](NormGate.lean) 将各步串起来。有限的判定均交给内核计算。

最后令
$$
 H_*=46\,146\,248\,403\,701\,103\,337\,680 .
$$
此时 $N\bmod H_*\le4$。由于 $N\ge5$，必有 $N\ge H_*$。这一步不需要事先给 $j$ 规定搜索范围。

## 3. 对数线性形式给出相反方向的界

令
$$
 K=\lfloor (j+4)/2\rfloor,\quad d=c\,10^{(j+4)\bmod2},\quad D=b(400c-b).
$$
则 $1\le d\le1000$，$1\le D\le40000$，且 $S^2=4d\cdot10^{2K}-D$。以下证明 $K<10^{20}$。反设 $K\ge10^{20}$。若 $d$ 是平方，紧邻 $(2\sqrt d\,10^K)^2$ 的下一个较小平方与之相差 $4\sqrt d\,10^K-1>D$，已矛盾。

对于每个非平方的 $1<d\le1000$，有正整数 $x_0,y_0$ 使
$$
 x_0^2-d y_0^2=1,\qquad 2<\epsilon=x_0+y_0\sqrt d<2x_0<10^{100}.
$$
在本目录运行 `python3 TinyNorm.py` 即可逐个核对这些整数等式。[程序](TinyNorm.py) 用连分数找证据，只需验证输出满足上述条件。最大的 $2x_0$ 是 $32843316485931820550111680944540942098$。同一程序还独立复算了第 2 节的余数类，使用所有符合每轮条件且小于 40000 的素数。

在实二次域 $\mathbb Q(\sqrt d)$ 取
$$
 \alpha=S+2\sqrt d\,10^K,\qquad
 m=\lfloor\log\alpha/\log\epsilon\rfloor,\qquad
 \beta=\alpha\epsilon^{-m},\qquad \gamma=\beta/(4\sqrt d).
$$
有 $2\sqrt d\,10^K<\alpha<4\sqrt d\,10^K$，所以 $1\le m\le10K$。$\epsilon$ 是范数 1 的单位，$\beta$ 是范数 $-D$ 的代数整数，$1\le\beta<\epsilon$，共轭的绝对值至多为 $D$。于是
$$
 0<\left|\gamma\epsilon^m10^{-K}-1\right|
 =\frac{D}{4\sqrt d\,10^K\alpha}<5000\cdot10^{-2K}.
$$
使用[此文定理 1 给出的 Matveev 显式不等式](https://link.springer.com/article/10.1007/s00025-024-02156-w)。取三个正实代数数 $\gamma,\epsilon,10$，指数 $1,m,-K$，指数界 $B=10K$，域次数为 2。对绝对对数高度 $h$，有
$$
 2h(\epsilon)=\log\epsilon,\quad 2h(\beta)\le\log\epsilon+\log40000,\quad
 2h(\gamma)\le 2h(\beta)+2\log(4\sqrt{1000}).
$$
故分别可用 $300,250,5$ 控制 $2h$、对数绝对值与 $0.16$ 的最大值。由
$$
 1.4\cdot30^6\cdot3^{4.5}\cdot4(1+\log2)\cdot300\cdot250\cdot5<10^{18}
$$
可得
$$
 2K\log10-\log5000 < 10^{18}(1+\log(10K)).
$$
在 $K=10^{20}$ 时该不等式已经不成立，此后左端增长更快。因此 $N=j+2<2\cdot10^{20}$，与第 2 节矛盾，引理得证。

## 4. 回到两条位数界

用
$$
 F(h,l)=Mh^2+10^{g+1}l(10 M A l+(M+100)h).
$$
当 $F(h,l)=0$ 且 $h>0$ 时，$l\ne0$，相应的二次方程有有理根，得到 (1)。还可以交换 $x,y$ 的顺序，使得
$$
 Mh+10Tlx=0, \tag{4}
$$
因为 $(Mh+10Tlx)(Mh+10Tly)=MF(h,l)$。见 [NormAssign.lean](NormAssign.lean)。

**对 $q$ 的表示。** 如果第一条界不成立，[整数余式](LastHeight.md#2-小整数必须为零)给出 $U=Mu-100w>0$，以及
$$
 F(10^g U,-Mv)=0.
$$
此时 (4) 给出 $10^g U=10Tvx$。由 $\gcd(M,w)=1$ 得 $\gcd(M,U)=1$，从而 $\gcd(M,x)=1$。由 (1) 得 $M^2\mid y$，矛盾。

**对 $r$ 的表示。** 如果第二条界不成立，[`sharper`](SharperHeight.lean) 给出
$$
 F(Mu,10w-Mv)=0.
$$
此时 (4) 给出 $M^2u=-10T(10w-Mv)x$。由 $\gcd(M,w)=1$ 得 $M^2\mid x$，同样矛盾。

## 5. 分母不互素时，哪些素数会落在哪个根上

还可提取一个必要条件。设表示是本原的，即 $\gcd(u,w,|v|)=1$。如果对应的位数界失效，必有
$$
 1<\gcd(M,w)<M,\qquad \gcd\big(\gcd(M,w),\,M/\gcd(M,w)\big)=1.
$$
更精确地，每个 $p^e\parallel M$ 都满足 $p\nmid w$ 或 $p^e\parallel w$。

事实上，$p\nmid w$ 时按第 4 节的论证，$q$ 的表示把 $p^{2e}$ 分给 $y$，$r$ 的表示把它分给 $x$。当 $p\mid w$ 时，本原性与 $p\nmid10$ 保证 $p\nmid uv$。对 $q$ 的表示，$p\mid U$，所以 $p\mid x$，从而 $p^{2e}\mid x$，推出 $p^{2e}\mid Mu-100w$。这迫使 $v_p(w)=e$。对 $r$ 的表示，$p\mid10w-Mv$，而 $M^2u$ 在 $p$ 处的赋值恰为 $2e$。因此 $x$ 不可能再带有 $p^{2e}$，只能由 $y$ 带有，且 $v_p(10w-Mv)=2e$，仍得 $v_p(w)=e$。两个根必须都分得素因数，即得断言。

这一节的赋值细化是纸面推导。若 $w$ 有非平凡的因子与 $M$ 相同，上述条件尚未排除所有可能。

## 6. 分到两边的数都得增长

现在用上 $A=a(M)$ 的数字顺序。在 (1) 中令 $M=UV$，把 $p^e\parallel M$ 依照 $p\mid x$ 或 $p\mid y$ 分给 $U$ 或 $V$。对任意固定 $\eta>0$，当 $M$ 充分大时，
$$
 \boxed{\min(U,V)>(\log M)^{1/8-\eta}.} \tag{5}
$$
于是第 5 节中 $\gcd(M,w)$ 和 $M/\gcd(M,w)$ 也都必须超过这个门槛。特别地，若 $w$ 去掉 2、5 的所有幂后有界，开头的两条位数界都对充分大的 $M$ 成立。此处允许 $u,v$ 随 $M$ 任意变化。这里没有给出“充分大”的有效数值。

只需证明 $0<\eta<1/8$。反设有一列 $M\to\infty$ 的反例，交换两根使 $V\le(\log M)^{1/8-\eta}$。同第 1 节，$x/z=U^2a,\ y/z=V^2b$，其中 $a,b$ 是正整数，$zab=A$。故
$$
 M^2 a+V^4 b=V^2 T(M+100),\qquad
 c=V^2 T-(M-100)a,\qquad
 c(M+100)=10000a+V^4 b . \tag{6}
$$
特别地 $c$ 为正整数。

若 $V^4 b\le M/2$，则 $10000a>M/2$，从而 $T\gg M^2/V^2$，$10^g\ge T^2\ge M^{4-o(1)}$。这违反了[平方距离的 $24/7$ 上界](SplitDistance.md#4-统一处理无理平方根)。所以 $b>M/(2V^4)$。结合 $100ab<M$ 得 $a<V^4/50$，由 (6) 还得 $c=O(V^4)$。

置 $E=100a-c$。由 $aM=V^2T+E$ 及 $V\mid M$ 得 $V\mid E$，令 $d=E/V$。由 (6) 消去 $M$ 有
$$
 \boxed{
 aM=V^2\cdot10^j+Vd,\qquad
 V^2 A=zc\cdot10^j-zd^2 .
 } \tag{7}
$$
这里第二式可以直接核算为 $V^4 ab=cV^2T-(100a-c)^2$。由于 $U,V$ 互素且 $V$ 与 10 互素，$V$ 与 $a$ 也互素。因此当 $V>1$ 时，由 $aU=VT+d$ 知 $d$ 与 $V$ 互素，特别地 $d\ne0$。第 1 至 3 节已排除 $V=1$。

由第一式知 $j=\log_{10}M+O(\log\log M)$，并且 (7) 的所有系数绝对值都至多为 $j$ 的固定次幂。取 $1/4-2\eta<\rho<1/4$，则 $V^2\le j^\rho$。现在对 (7) 用[编码与整数共用一个大位值的引理](SparseEnds.md#1-通用引理)选项一，取 $h=j,\lambda=0$。常数项 $Vd$ 非零，$-zd^2<0$，所有假设都满足。该引理给出 $M=Bp$，其中 $p$ 是最大的素因数，只出现一次，且 $\log B=o(j)$。若 $B=1$，则 $100A<M$ 不可能。因此 $B\ge2$ 且 $p\ge B^{20}$。但[大素因数排除平方分裂的定理](SplitDigits.md)已经排除这种情况，矛盾。

本节使用子空间定理及前面的纸面引理。仅对判别式分裂的前缀得到 (5)，没有给一般不动点增加这一假设。
