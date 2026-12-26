# 多大的公因数可以反复出现

设 $P_k(x)=\prod_{i=1}^k(x+i)$，$k\ge7$，$m\ge n+k$，$P_k(m)=4P_k(n)$。用自然对数，置
$$
 H=\log n,\quad K=\log(2k),\quad
 J=1+\max(0,\log(k^2/H)),\quad R=\min(k,\sqrt{H/J}),\quad W=H/R.
$$
记 $w_{ij}=\log\gcd(n+i,m+j)$，其中 $1\le i,j\le k$。本篇证明如下限制。

**一、所有位置中的大值。** 对任意固定 $0<\epsilon<1$，
$$
 \boxed{\displaystyle
      \sum_{w_{ij}>128W}w_{ij}^2
                     \ll_\epsilon H^2(1+k^2/H)^\epsilon .}       \tag{1}
$$
在 $H\ge K^{11}$ 时，还有不使用有效 Mordell 定理的上界
$$
               \sum_{w_{ij}>128W} w_{ij}^2\ll H^2 J^{19}.          \tag{2}
$$
$H\le k^2$ 时以前只在 $w_{ij}>128k$ 的部分有[常数倍 $H^2$ 的估计](unitbalance.md)。这里将门槛降至 $128\sqrt{H(1+\log(k^2/H))}$，代价是允许平方和多出一个因子。在原门槛以上仍可用较强的旧界。

**二、需要多少个不同的大素数。** 只计算 $p>k$ 的贡献，记
$$
 b_{ij}=\sum_{p>k}\min(v_p(n+i),v_p(m+j))\log p .
$$
对所有高度有
$$
 \boxed{\displaystyle
     \sum b_{ij}^2\ll kH W,\qquad
     \#\{p>k:p\mid P_k(n)\}\ \ge\ \#\{(i,j):b_{ij}>0\}
                           \ \gg\ kR .}                            \tag{3}
$$
这里及下文的 $p$ 均取素数。(3) 可完全避开有效 Mordell 定理。例子是 $H=k^2/\log k$ 的量级，此时至少有常数倍的 $k^2/\sqrt{\log k\log\log k}$ 个位置必须出现，原来的[位置数下界](distribution.md)在这里给出常数倍的 $k^2/\log k$。在 $H$ 达到 $k^2$ 的量级时，(3) 已要求出现正比例的位置。

**三、每个数的素因子。** 用 $\omega(z)$ 记不同素因子个数。在两段中任选一段 $I$，若 (1) 或 (2) 的右侧写成 $O(H^2 B)$，则
$$
 \begin{aligned}
 \#\{z\in I:\omega(z)<R/1024\}&\ll R B,\\
 \#\{z\in I:\text{某个素数幂 }p^a\mid z,\ p^a>4k e^{128W}\}
                            &\ll R^2 B.
 \end{aligned}                                                    \tag{4}
$$
隐含常数可依赖 (1) 中的 $\epsilon$。若 $H=o(k^2)$，取任意 $\epsilon<1/2$，则第一行的例外占比趋于零。由[长度下界](gap.md)，$R$ 沿长度趋于无穷的假想解序列趋于无穷。

这些是对一组假想解的必要条件。没有用它们排除所有解，尚未经独立复核或 Lean 形式化。

## 1. 按门槛构造曲线

只需讨论 $H\le k^2$。令 $t$ 为正整数，$t\le R$，置
$$
 A_t=1+\log(k/t),\qquad h=H/t,\qquad
              N(t)=\#\{(i,j):w_{ij}>64h\}.
$$
有
$$
               tA_t\le h .                                       \tag{5}
$$
事实上 $x^2(1+\log(k/x))$ 在 $(0,k]$ 上递增，在 $x=R$ 处用 $1+\log(k/R)=(1+J+\log J)/2\le J$ 即得。

用 $E_a(X)=\binom{-X-1}a$，取 $a+c\le t$ 的 $E_a(X)E_c(Y)$ 作基。存在非零有理系数多项式 $F$ 使
$$
 F(n,m)=0,\qquad
 F=\sum_{a+c\le t} z_{ac} E_a(X)E_c(Y),\quad
 z_{ac}\in\mathbb Z,\quad |z_{ac}|\le e^{8h}.                     \tag{6}
$$
只在假想解本身施加一个方程。记 $M=\binom{t+2}2$，$B_0=e^{8h}$。先让各系数在 $[0,B_0]$ 取整数，输入数超过 $B_0^M$。由 $n>k^2/3,\ m<3n$，每项在 $(n,m)$ 代入后是绝对值至多 $(4n)^t$ 的整数，故可能的输出数至多 $3MB_0(4n)^t$。用 $H>2,\ h\ge t,\ \log(3M)\le3t$ 可知 $(M-1)8h>\log(3M)+t\log(4n)$。取同值的两组之差即得 (6)。

在 $T=(-i,-j)$ 处作二元 Taylor 展开，任一非零的 $s$ 阶系数 $f$ 满足
$$
        \log |f|\le16h,\qquad
        \log\operatorname{den}(f)\le 4t(1+\log(1+s)).              \tag{7}
$$
在以 $T$ 为中心的两个单位圆上，单项基函数绝对值至多 $(2k)^{a+c}/(a!c!)\le (4e k/t)^t$，用 Cauchy 估计、(5) 及 $\log M\le3t$ 得第一式。对第二式，记 $L_j=\mathrm{lcm}(1,\ldots,j)$，一元 $s$ 阶以内的分母均整除
$$
                     \prod_{u=1}^{\min(t,s)}L_{\lfloor t/u\rfloor}.
$$
由二项式加法，平移到整数后只须处理 $\binom{X}a$ 的系数。其中每项的分母可取为至多 $s$ 个不同的 $[1,t]$ 内整数之积，每级素数幂 $q$ 在这些整数中的倍数个数至多 $\min(s,\lfloor t/q\rfloor)$。上述最小公倍数的乘积逐级给出了这些上界。两变量相乘，再用 $\log L_j\le 2j$ 得证。

## 2. 处理额外因子和小素数

在有理数上分解 $F=U^\mu V$，只选一个经过 $(n,m)$ 的本原不可约整系数因子 $U$，$\mu\ge1$，$U\nmid V$。即使 $V(n,m)=0$ 也不影响后面论证。由于 $t!F$ 整系数，Gauss 引理给出 $t! V$ 也整系数。

考虑 $U(T)\ne0$ 的位置，记 $s_T=\operatorname{ord}_T F=\operatorname{ord}_T V$，取 $F$ 的一个非零最低次 Taylor 系数 $f$。则 $t!f$ 是 $U(T)^\mu$ 的整数倍。因为 $U(n,m)=0$，有 $\gcd(n+i,m+j)\mid U(T)$。记 $e_p(T)=\min(v_p(n+i),v_p(m+j))$，由 (7) 得
$$
   w_{ij}\le 16h+4t(1+\log(1+s_T))
                 +\sum_{p\le t}\min(e_p(T),v_p(t!))\log p.        \tag{8}
$$
最后一项不能对每个位置都用 $\log(t!)$，这在 $t$ 接近 $k$ 时会多出对数。先将 $e_p(T)$ 截至 $\ell_p=\lfloor\log_p k\rfloor$。截断后该项至多
$$
   \sum_{p\le t}\ell_p\log p\le
   \log L_t+\sum_{p\le t}\big(\log(k/t)+\log p\big)
                   \le4t+t\log(k/t)\le4h.
$$
对每个 $p$，$\min(e_p(T),v_p(t!))$ 超过 $\ell_p$ 的部分至多落入一个位置，因为 $p^{\ell_p+1}>k$。故剩余项 $b_T'\ge0$ 的总和至多 $\log(t!)$。满足 $b_T'>h$ 的位置数至多 $t^2$，由 $\log(t!)\le t\log t$ 及 (5) 即得。

若 $b_T'\le h,\ w_{ij}>64h$，由 (8) 得 $\log(1+s_T)>4h/t\ge4A_t$，所以 $s_T\ge(k/t)^2$。而 $\sum_T s_T\le tk$，因为提出垂直直线因子后，在每一条竖线上可对剩余多项式应用一元的重数和界。因此这样的位置至多 $tk(t/k)^2\le t^2$ 个。这一步可把 $s_T$ 扩充为所有位置上的 $F$ 的普通消失阶。

于是
$$
                   N(t)\le 2t^2+\#\{T:U(T)=0\}.                  \tag{9}
$$
特别地，无需假定 (6) 找出的多项式不可约，也没有把重复因子当作简单零点。

## 3. 合并各个大小门槛

由[弧上的格点数式 (5)](arcs.md#3-曲线还经过假想解时)，对 (9) 中 $d=\deg U\le t$ 得
$$
 \begin{aligned}
 N(t)&\ll t^2(k/t)^{2/3},\\
 N(t)&\ll_\epsilon t^2(k/t)^\epsilon,\\
 H\ge K^{11}\quad&\Longrightarrow\quad N(t)\ll t^2 A_t^{18}.
 \end{aligned}                                                     \tag{10}
$$
最后一式用了 $d^2 A_d^{18}\le C t^2 A_t^{18}$，因为令 $x=\log(t/d)$ 时 $e^{-2x}(1+x)^{18}$ 在 $x\ge0$ 有界。

对 $H\ge k^2$，$W=H/k\ge k$，故 [原平方和界](unitbalance.md)直接给出 (1)、(2)。设 $H<k^2$，仍将 $w_{ij}>128 k$ 的部分用该文界为 $O(H^2)$。余下对每个 $128W<w_{ij}\le128k$，令 $t$ 为严格大于 $64 H/w_{ij}$ 的最小的 2 的整数次幂。因为 $w_{ij}\le H+1$，有
$$
       1\le t,\qquad H/(2k)\le t\le128 H/w_{ij}<R,\qquad
                       64H/t<w_{ij}\le128H/t.
$$
每组的平方和至多 $(128H/t)^2 N(t)$。用 (10) 第二行，对所有这些 $t$ 按等比级数求和，即得 (1)。用第三行时 $A_t\le J+\log2$，且只有 $O(J)$ 组，因为 $2k R/H\le 2k/\sqrt H$。这就得到 (2)。用第一行还可得不依赖高度定理的计数版本
$$
          \sum_{w_{ij}>128 W}w_{ij}^2\ll H^2 k^{2/3}.              \tag{11}
$$
这里对 $w>128k$ 的部分仍引用[原平方和界](unitbalance.md)，它使用平面曲线和解析估计。

## 4. 使用乘积比

两个区间内同一素数的总赋值相等，只有 2 处后段多 2。$p>k$ 时每段至多一个数被 $p$ 整除，故
$$
                 \sum b_{ij}=(1+o(1))kH.
$$
事实上小素数贡献至多 $\log k!+\pi(k)\log(n+k)$，见[素因子计数](distribution.md#1-要分配的素因子总量)。用 $K=o(H)$ 及 $\pi(k)=o(k)$ 即得渐近式。也可直接用该文的 $kH/5$ 下界处理 $k\ge1024$。较小的 $k$ 可用[已检查的起点下界](README.md)和 $\pi(k)\le(k+1)/2$ 得同阶下界。

在 $w_{ij}\le128W$ 的部分，用 $b_{ij}^2\le128W b_{ij}$。其余部分若 $H<K^{11}$，则 (11) 的上界不超过常数倍 $kH W$，因为 $R\le K^{11/2}\ll k^{1/3}$。若 $H\ge K^{11}$ 则用 (2)，有 $R J^{19}\ll k$，这是因为 $H\le k^2$ 时 $R/k=e^{(1-J)/2}/\sqrt J$，其余情形 $R=k,\ J=1$。这就证明了 (3) 的平方和界。Cauchy–Schwarz 不等式给出支持大小下界，不同位置需要不同的素数。这里没有将全部 $w_{ij}$ 的平方和也用 $kH W$ 来估计，因为小素数在方阵中可多次出现。

最后看单个数 $z$。设 $p^a\parallel z$，$a\log p>128 W+\log(4k)$。对每级 $p^e$，两段中该素数幂的倍数个数相差至多 1。故在另一区间中存在 $z'$ 满足
$$
             v_p(z')\ge a-\lfloor\log_p k\rfloor
                                    -2\mathbf 1_{p=2}.
$$
确实，在 $e>\lfloor\log_p k\rfloor$ 时两边的计数都是 0 或 1，各自的和等于最大赋值超出截断的部分。低阶偏差和乘积比的贡献合计至多为右侧所扣的两项。因此该素数使对应的 $w_{ij}$ 增加至少 $a\log p-\log(4k)>128W$。同一 $z$ 的不同素数若选到同一个 $z'$，各项仍能相加。

于是含这种素数幂的数至多有 $O(H^2 B/W^2)=O(R^2 B)$ 个。若 $\omega(z)<R/1024$，则只将各素数超过 $128W+\log(4k)$ 的部分计入，仍有
$$
       \log z-\omega(z)(128W+\log(4k))> H/2.
$$
这里 $\log z\ge H$，且 $\log(4k)\le 4W$。后一界可由 $H\ge\log k$ 和 $H(1+\log(k^2/H))$ 在 $H\le k^2$ 时递增得到。每个这样的 $z$ 需要在 $w>128W$ 部分至少 $H/2$ 的权重，而总权重至多是该处平方和除以 $128W$。这证明了 (4) 第一行。

若只数大于 $k$ 的素因子，可以在 (4) 第一行的右侧再加 $O(kK/H+\pi(k)/R)$。先剔除分摊到的低阶小素数贡献超过 $H/8$ 的数。每个 $p\le k$ 截到 $\lfloor\log_p k\rfloor$ 阶，两段分别合计 $O(kK)$。再剔除含有至少 $R/1024$ 个超过该截断的不同小素数的数。每个小素数在每段最多出现一次这样的超额，故所加的两项足够。其余数若含有少于 $R/1024$ 个大素数，总共还需要计入的素数少于 $R/512$ 个，扣除各自的 $128W+\log(4k)$ 后仍有超过 $H/2$ 的权重。前面的证明再次适用。

## 5. 有限复核

在本目录以 python-flint 0.9.0 运行 `python3 -B -O scales.py`。本次[脚本](scales.py)完成以下检查。

* 在三元整系数多项式环中重算[四次曲线提升](lift.md#4-亏格一和一个无穷远点)的恒等式，包括原坐标的恢复及局部的单位条件。
* 在 $y=x^{l+1}$ 上核算 $1\le l\le8$ 的 164 个前缀 Wronskian，另核对取值行列式在平移和缩放时的变化。
* 构造 125 个方阵，使多项式既有经过目标的因子，也有在格点上重复消失的其他因子。在 176311 个位置上核对首项整除、Taylor 分母和小素数损失。消失阶 0 到 5 各有 103481、63153、4859、2501、1664、653 个位置。

这些测试会在条件不满足时抛出异常，直接检验推导中的环节。测试用的整数对不必满足乘积比为 4，不能把这项核对计入原问题的搜索范围。
