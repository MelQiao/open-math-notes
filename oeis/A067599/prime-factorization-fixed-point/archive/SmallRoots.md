# 把分母的一部分交给一条二次同余式

本页证明[整数商计数](MoreQuotients.md)中独立于平移素数比较的部分。假设狄利克雷 $L$ 函数及下面用到的数域的戴德金 ζ 函数满足 GRH。小素数在分母中会使商的筛选条件多一层，处理这一层的恒等式已在 [SmallBlock.lean](SmallBlock.lean) 中核验。这里的平均估计是纸面证明。

## 1. 在较短的前缀上获得额外权重

令 $n$ 趋于无穷，$n<N\le 2n,\ L_0=n\log10,\ L=N\log10,\ u_0=\log L_0,\ u=\log L$。常数取
$$
 \alpha=10^{-16},\qquad \beta=\alpha/1000,\qquad W=L^\alpha,
 \qquad \delta=9/(100\log10).
$$
取 $X=10^N$，$x=3X/10$。要构造
$$
 m=Fz l=G l,\qquad F=3^e R,\quad G=Fz,
$$
其中 $z,l$ 为素数，$R$ 无平方因子。先构造 $F\le L_0^\beta$，使
$$
 \sum_F 1/F\ \ge\ u_0^{\delta-o(1)}. \tag{1}
$$

设 $R$ 取至多 $\lfloor\log u_0\rfloor$ 个不同素数的乘积，允许空积，素数在
$$
 (\log u_0)^2 < p\le \exp\big(\beta u_0/(\log u_0)^2\big).
$$
记 $\ell(v)$ 为位数，$J=\sum_{p\mid R}(\ell(p)+1)$，$f(R)=R/10^J$。选最小正整数 $e$ 使
$$
 I_F=3^e f(R)10^{-3-\ell(e)}\ge36.
$$
从 1 起每步至多乘 3，故 $36\le I_F<108$。由 $f(R)\ge 0.01^{\log u_0}$ 得 $e\ll\log u_0$，$F\le L_0^\beta$ 且 $3^{-e}\gg f(R)/\log u_0$。按[十进制区间的素数和](PrimitiveCount.md#3-为什么指数里会多出-delta)，
$$
 \sum_R f(R)/R = u_0^{\delta+o(1)}.
$$
确实，上述素数的 $\sum 10^{-1-\ell(p)}=(\delta+o(1))\log u_0$。按欧拉乘积求和，超过因子个数限制的部分至多 $u_0^{2\delta-\log 2+o(1)}$，这是在每个素数上乘 2 后再除以 $2^{\lfloor\log u_0\rfloor}$ 得到的。(1) 随之成立。

对每个 $F$、每个满足 $L_0^{20\beta}\le Y=10^k\le L_0^{30\beta}$ 的整数 $k$，取
$$
 0.4Y<z\le0.41Y,\qquad x<l\le2x.
$$
有 $G\le W^{1/20}$。$A=a(m)$ 以 3 开头，长度为 $D_0=1+\ell(e)+J+k+1+N+1$。由
$$
 4.32\le m/10^{D_0}= I_F (z/Y)(l/X)<26.568
$$
和 $0.3\le A/10^{D_0}<0.4$，得 $10A<B=m-10\le100A$。还可写成
$$
 G A=10 B+H,\qquad
 H=Fz\big((a(F)10^{k+1}+10z+1)10^{N+1}+1\big)+100. \tag{2}
$$
对 $z\bmod49$ 指定一个单位类，使 $Fz+100$ 和 $a(F)10^{k+1}+10z+1$ 均不被 7 整除。这在 6 个模 7 单位中至多排掉两个。由于 10 模 49 的阶为 42，恰有一类 $N\bmod42$ 使 $H\equiv7\bmod49$。此后只取该类的 $N$，以及选定类中的素数 $z$，记其集合为 $\mathcal Z$。有
$$
 |\mathcal Z|\asymp Y/\log Y,\qquad
 \sum_{k}\sum_{z\in\mathcal Z}\frac1z\asymp1. \tag{3}
$$
这里 $k$ 的范围与 $F,N$ 的限制只按前述顺序使用。为不同 $F,k$ 选取的 $N$ 的类可以不同，最后先对 $N$ 求和。

## 2. 让小因子本身提供可用的位数

取 $V_*=W^{500u}$，$S=\prod_{p\le W}p^{\lfloor\log V_*/\log p\rfloor}$，用 $j$ 表示 $0\le j<S$ 的整数。若 $d+1\equiv j\bmod S$，对任意 $p\le W,\ p\nmid10$，都有 $10^{d+1}\equiv10^j\bmod p^2$，因为 $p(p-1)\mid S$。令
$$
 {\cal R}_0=\{p\ {\rm prime}:(\log u)^2<p\le \exp(\beta u/(\log u)^2),\ p\nmid F\}.
$$
在下文总取 $n$ 足够大，这些 $p$ 都大于 7 且小于 $z$ 和 $W$。要选出无平方因子数 $D\le L^\beta$，使 $p\mid D$ 时 $p\in{\cal R}_0$，且
$$
 D\mid H10^j+G . \tag{4}
$$
这可以在选 $l$ 前判断。若将来 $B=DU P$ 且 $(D,UP)=1$，(4) 已给出 $D$ 部分的整除。对 $p\mid D$，要再避免 $p\mid Q_d$，只需
$$
 10^{j+1}U P+(H10^j+G)/D\not\equiv0\bmod p . \tag{5}
$$
事实上 $G U P Q_d=10^{d+2}U P+(H10^{d+1}+G)/D$，且 $p\nmid GUP$。用 $j$ 替换 $d+1$ 时，除以 $D$ 之前有模 $p^2$ 的等式，同时差是 $D$ 的倍数，故除后仍有模 $p$ 的等式。这给出 (5)。

**结论。** 对任意固定 $0<\epsilon<1/100$，可对每个 $(z,j)$ 选出满足 (4) 的一族 $D$，记数目为 $M(z,j)$。它们满足
$$
 0\le M(z,j)\le u^{1.43},\qquad
 \frac1{S|\mathcal Z|}\sum_{z\in\mathcal Z}\sum_{j=0}^{S-1}M(z,j)
      \gg_\epsilon u^{1-\epsilon}. \tag{6}
$$
所以对每个 $z$ 任意删掉 $S u^{-1/2+o(1)}$ 个 $j$ 后，(6) 仍成立。这里小因子可来自许多共享乘法阶因子的素数，无需假设它们对 $j$ 的限制相互独立。

## 3. 证明 (6)

把 (4) 的模 $p$ 条件视为 $z$ 的二次方程。除以 $F10^j$ 后，它是
$$
 10^{N+2}z^2+(C+10^{-j})z+100/F=0,\qquad
 C=(a(F)10^{k+1}+1)10^{N+1}+1 .
$$
判别式为 $(C+10^{-j})^2-K_1$，$K_1=400\cdot10^{N+2}/F\ne0$。根均非零。令 $r_j(p)$ 是模 $p$ 根的个数，令 $q_j(p)=r_j(p)/(p-1)$。有
$$
 \mathbf E_j\sum_{p\in{\cal R}_0}q_j(p)=(1+o(1))\log u. \tag{7}
$$

先去掉 $o(\log u)$ 的素数倒数和，保证 $h_p=(p-1)/\operatorname{ord}_p10\le p^{1/4}$。具体地，按 $(Z,2Z]$ 分段，$h_p$ 含大于 $\log Z$ 的素因数时使用[Hooley 界](PrimitiveCount.md#1-用到的两个外部结果)。若所有素因数都不超过 $\log Z$，但 $h_p>p^{1/4}$，则 $h_p$ 有一个 $t$ 在 $[(\log Z)^{1/2},(\log Z)^{3/2}]$ 内。此时 $p$ 在 $\mathbb Q(\zeta_t,10^{1/t})$ 中完全分裂，该域次数至少为 $t\varphi(t)/2$，由[实共轭与 2 进赋值的论证](Divergence.md#3-权重在素数上的均值)可知。用 GRH 下的有效 Chebotarev 估计，主项与 $Z/\log Z$ 的比为 $O(\sum_{t\ge\sqrt{\log Z}}1/(t\varphi(t)))=o(1)$，总误差至多 $Z^{1/2}(\log Z)^{O(1)}$。

因 $p-1\mid S$，$10^{-j}$ 在 $\langle10\rangle$ 上均匀，与均匀非零 $v$ 的 $v^{h_p}$ 同分布。[乘法特征 Weil 界，Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35)用于 $(C+v^{h_p})^2-K_1$，给出二次特征平均为 $O(h_p/\sqrt p)$。这个首一多项式有单根，因为 $C\pm\sqrt{K_1}$ 至少一个非零，且 $p\nmid2h_p$。所以留下的素数上 $\mathbf E_j r_j(p)=1+o(1)$。又 $F$ 中要去掉的素数至多 $1+\log u_0$ 个，按下端点计其影响为 $o(1)$。Mertens 估计得到 (7)。

对任意 $j$，(7) 内部的和至多 $(2+o(1))\log u$，所以至少有 $\gg_\epsilon S$ 个 $j$ 使它不小于 $(1-\epsilon/2)\log u$。其余 $j$ 的 $M$ 置零。对保留的 $j$，顺次取素数，刚达到该下界即停，得到 $\mathcal R_j$，满足
$$
 \lambda_j:=\sum_{p\in\mathcal R_j}q_j(p)=(1-\epsilon/2)\log u+o(1).
$$
这里的选择只依赖 $j,F,k,N$。

取 $\mathcal D_j$ 为 $\mathcal R_j$ 中至多 $\lfloor(\log u)^2\rfloor$ 个不同素数的一切乘积，均不超过 $L^\beta$。对 $z$ 均匀取自 $\mathcal Z$，定义
$$
 \mathcal T(z)=\{p\in\mathcal R_j:p\mid H10^j+G\},\qquad
 b(z)=\#\{D\in\mathcal D_j:D\mid H10^j+G\}.
$$
任取 $D\in\mathcal D_j$，并允许另加一个素数 $p\in\mathcal R_j$，可用素数等差数列的 GRH 估计。这给出
$$
 \mathbf E_z b(z)
  =\sum_{D\in\mathcal D_j}\prod_{p\mid D}q_j(p)+o(1)
  \asymp \exp(\lambda_j).
$$
确实，模数不超过 $49L^{2\beta}$，模 49 的类预先固定，其他各处根数由中国剩余定理相乘。即使用 $L^{2\beta}$ 个单位类、$O(L^{2\beta})$ 个交集和每类 $O(Y^{1/2}\log^2 Y)$ 的误差，除以 $|\mathcal Z|$ 后仍为 $o(1)$，因为 $Y\ge L_0^{20\beta}$。欧拉乘积的二次误差为 $o(1)$，超过因子个数上限的尾项用 $2^{-\lfloor(\log u)^2\rfloor}\exp(2\lambda_j)$ 控制。

还需要
$$
 \mathbf E_z\, b(z)|\mathcal T(z)|\ \le\ 2\lambda_j\,\mathbf E_z b(z)+o(1).
$$
固定 $p$，对每个已选 $D$ 删除其中的 $p$。每个像至多有两个原像，且像仍在 $\mathcal D_j$。在像上另加 $p$ 的根条件，平均值至多为原来乘 $q_j(p)$ 加上前述可求和的误差。对 $p$ 求和即得。[RootMultiplicity.lean](RootMultiplicity.lean) 中的 `root_moment` 给出保留误差的有限求和不等式。

最后只保留 $|\mathcal T(z)|\le\lfloor2.05\log u\rfloor$ 的 $z$，其余置零。按上式，丢失的 $b$ 质量占比至多 $2/2.05+o(1)$。留下的 $M=b(z)\le2^{|\mathcal T(z)|}\le u^{1.43}$。平均 $j$ 即得 (6)。任意删去的那部分至多贡献 $u^{0.93+o(1)}$，这也说明保留比例的常数虽小，仍足以继续使用。
