# 在同一位数上同时筛选多项

[单个前缀的计数](DenseEnergy.md)控制一个商。这里要让 $k$ 个不同的商同时通过，而且允许 $k$ 增长。直接把所有前缀的权重相乘，会让少量下标取得过高的权重。我们在每个下标上先选出合适的前缀，再估计这次选择对傅里叶展开的影响。

本页是有限的分析引理，不使用素数分布假设。见[应用及其外部条件](JointRows.md)。除文末指出的部分外，这是纸面证明。

## 1. 设定与结论

取充分大的 $Z$，记 $L=\log Z,\ u=\log L,\ Y=Z^{1/u^{402}}$。使用[最小周期投影](WeightedSieve.md#2-频率的最小周期) $\Delta_b$ 和[平方根权重](EnergySieve.md#2-短区间定理)中的 $\phi,\widehat\phi,\Psi_v$。设完整周期为 $M$，自变量 $t$ 在模 $M$ 的剩余类上均匀分布。$\Omega(b)$ 计入素因数的重数，$\Omega_>(b)$ 只数大于 $Y$ 的部分。

有 $m\le Z$ 个标号。每个标号 $i$ 附有至多 $Z$ 个禁类 $E_{ip}$，这里 $p$ 是类的编号。每个类为空或是一个模 $h_{ip}\mid M$ 的剩余类，$1\le h_{ip}\le Z$。给定 $1\le k\le m$。对某些有序对 $i\ne j$ 还给出至多 $Z$ 个附加禁类 $C_{ijp}$，其周期 $h_{ijp}\mid M$ 也至多为 $Z$。每个附加禁类只在 $i,j$ 同时入选时生效。记
$$
 D=\frac1m\sum_{i\ne j,p}\mathbf P(C_{ijp}).
$$

每个 $i$ 有非负函数 $s_i$，在 $E_{ip}$ 上为零。以下常数均统一，$0<\gamma\le1,\ B\ge1,\ B\le L^{C_0}$。要求
$$
 \gamma\le\mathbf E s_i^2\le1,\qquad s_i^2\le B,\qquad
 kB^2(1+D)L/m=o(1). \tag{1}
$$
设 $e_i(b)=\|\Delta_b s_i\|_2^2$，要求
$$
 \sum_{b\mid M}e_i(b)\left(\frac{\log b}{L}
       +\frac{\Omega(b)}{u^2}
       +\frac{\Omega_>(b)}{(1+\log u)^2}\right)\ll1 . \tag{2}
$$
对非空的 $E_{ip}$，设在模 $h=h_{ip}$ 每个类上都有 $\mathbf E(s_i^2\mid t\bmod h)\le W_{ip}$，要求
$$
 \sum_p\frac{W_{ip}}{h_{ip}}\frac{\log h_{ip}}L
 \int|\widehat\phi(v)|v^2\Psi_v(h_{ip})^2\,dv\ll1 . \tag{3}
$$
对附加禁类只需要一个带约数权重的总和条件
$$
 \frac{B^2}{m^2}\sum_{i\ne j,p}
 \mathbf P(C_{ijp})\,\tau(h_{ijp})^6=o(1). \tag{4}
$$
所有这些要求可以在同一列增长的参数上理解，其中 $k$ 也可以固定。空类在所有和式中均略去。

**结论。** 存在只依赖一致常数的 $C>0$。至少有 $(m/L^C)^k$ 个互异标号组成的有序 $k$ 元组 $S$，使得在任意连续 $T\ge Z^{Ck}$ 个整数中，至少有 $T L^{-Ck}$ 个 $t$ 同时避开 $S$ 中全部标号的禁类、以及两端都在 $S$ 中的全部附加禁类。这里可为每个 $S$ 单独事先指定一个模 $M$ 的置换 $\theta_S$，只要它对每个 $h\mid M$ 都诱导模 $h$ 的置换。此时结论中的禁类在 $\theta_S(t)$ 处检验。

## 2. 同时选择标号

令 $r=(\sum_i s_i^2/m)^{1/2}$，$c=\sqrt{\gamma}/4$，$\chi=(r-c)_+$。在 $r>0$ 时令 $x_i=s_i/(r\sqrt m)$，否则任取非负单位向量 $x$。独立抽取 $n=2k$ 次，第 $a$ 次取标号 $i$ 的概率为 $x_i^2$。每个有序样本 $\sigma$ 得到平方根权重
$$
 U_\sigma(t)=\chi(t)\prod_{a=1}^n x_{\sigma_a}(t).
$$
总平方权重为 $\chi^2$，均值至少 $9\gamma/16$，因为 $\|r-\chi\|_2\le c$。在有权重的点上，$x_i^2\le B/(c^2m)$。

每个样本先去除重复标号，只留第一次。再删掉满足下列条件的所有 $i$，即原样本中存在 $j\ne i$ 和一个 $p$ 使得 $t\in C_{ijp}$。取剩下标号中最早的 $k$ 个，保持原次序，作为 $F_t(\sigma)$。不足 $k$ 个记作失败。聚合同一输出，令
$$
 H_S(t)=\left(\sum_{\sigma:\ F_t(\sigma)=S} U_\sigma(t)^2\right)^{1/2}.
$$
下面的 $S$ 不含失败。若 $H_S>0$，所有与 $S$ 有关的禁类都已经避开。

具体估计如下。
$$
 \begin{split}
 &\sum_S \mathbf E H_S^2\ge\gamma/2,\qquad
 \sum_S \mathbf E H_S^2\le1,\qquad H_S^2\le (C_1 B/m)^k,\\
 &\sum_{S\ni i} H_S^2\ll k s_i^2/m,\qquad
 \sum_{S\ni i,j} H_S^2\ll k^2 B^2/m^2\quad(i\ne j). \tag{5}
 \end{split}
$$
确实，先指定一处或两处抽取标号，再对位置求和，用 $\chi^2\le r^2$ 及 $r>c$，即得第二行。这个估计同样适用于只要求标号在原样本中出现的情形。指定整个输出时有 $\binom{2k}k\le4^k$ 种位置选择，得第一行的逐点上界。重复造成的删除数至多为相等位置对的数目，其加权期望 $\ll k^2 B/m$，因为 $\sum_i x_i^4\le\max_i x_i^2$。附加禁类导致的删除数按有序对求和，加权期望 $\ll k^2 B^2 D/m$。失败至少删掉 $k$ 个，故由 (1) 损失 $o(1)$ 的总质量。

## 3. 改动一个坐标会损失多少

给 $t$ 的一个素数 $q$ 坐标重抽第 $a$ 位起的所有高位，所得为 $t'$。如[重抽数位恒等式 (4)](EnergySieve.md#3-改动一个坐标的代价)，对任何实函数 $f$，
$$
 \frac12\mathbf E(f(t)-f(t'))^2
   =\sum_{b:\ q^a\mid b}\|\Delta_b f\|_2^2 .
$$
要估计的是
$$
 e(b)=\sum_S\|\Delta_b H_S\|_2^2.
$$
先不改变输出的标号。记 $r'=r(t')$，其余记号同理，$\lambda=\sum_i x_i x_i'\in[0,1]$。样本的平方距离满足
$$
 \begin{split}
 \sum_\sigma(U_\sigma-U_\sigma')^2
    &=(\chi-\chi')^2+2\chi\chi'(1-\lambda^n)\\
    &\le n\big((r-r')^2+2rr'(1-\lambda)\big)
     =\frac n m\sum_i(s_i-s_i')^2 .
 \end{split} \tag{6}
$$
这里只用 $1-\lambda^n\le n(1-\lambda)$ 和截去固定半径不增加半径差。

改变输出后，每个输出对应一组向量的二次范数。两范数之差不超过两向量之差的范数。故 $\sum_S(H_S-H'_S)^2$ 至多为 (6) 的左边加上
$$
 \sum_{\sigma:\ F_t(\sigma)\ne F_{t'}(\sigma)}
         (U_\sigma^2+{U_\sigma'}^2). \tag{7}
$$
输出改变，必有样本中的两个不同标号 $i,j$ 及某个 $p$，使 $C_{ijp}$ 的指示函数在两点取值不同。于是 $q^a\mid h_{ijp}$，并且至少一点属于这个类。由 (5) 的原样本版本，(7) 的均值
$$
 \ll \frac{k^2B^2}{m^2}
   \sum_{i\ne j,p:\ q^a\mid h_{ijp}}\mathbf P(C_{ijp}).
$$
这个估计不要求 $t,t'$ 独立。

对 $q^a$ 分别乘以 $\log q/L$、$1$、$\mathbf1_{q>Y}$ 并相加。第一种权重在 $h_{ijp}$ 上之和至多 1，后两种会产生 $\Omega(h_{ijp})$ 和 $\Omega_>(h_{ijp})$。对后两项用 $\Omega_>(h)\le\Omega(h)\le L/\log 2$ 及 (1)，直接有
$$
 \frac{k B^2}{m^2}\sum_{i\ne j,p}\mathbf P(C_{ijp})
 \left(\frac{\Omega(h_{ijp})}{u^2}+
       \frac{\Omega_>(h_{ijp})}{(1+\log u)^2}\right)\ll1 . \tag{8}
$$
由 (1)、(2)、(6) 及 (8) 得
$$
 \boxed{\qquad \sum_b e(b)
 \left(\frac{\log b}{L}+\frac{\Omega(b)}{u^2}
             +\frac{\Omega_>(b)}{(1+\log u)^2}\right)\ll k .\qquad} \tag{9}
$$

## 4. 控制禁类上的误差

给定充分小的固定 $\epsilon>0$，取充分大的固定 $A$。设
$$
 g_S=\sum_b\phi(\log b/(AkL))\,\Delta_b H_S,
$$
$w_S$ 为 $S$ 选中的全部禁类命中次数，包括两端都选中的附加禁类。由 (9) 和 $\phi$ 在 $[-1/2,1/2]$ 上等于 1，得
$$
 \sum_S\|g_S-H_S\|_2^2\ll1/A\le\epsilon^2.
$$

这里需要[单个禁类的估计 (8) 及其证明](EnergySieve.md#4-截去大周期以后每个被禁的类上剩下多少)。为便于核对，写出向量版本。对一个模 $h$ 的禁类 $E$，仅保留与该类有关的 $S$。若对模 $h$ 的每个剩余类 $x$ 有 $\mathbf E(\sum_S H_S^2\mid x)\le V$，且保留的 $H_S$ 在 $E$ 上均为零，则
$$
 \sum_S\mathbf E\mathbf1_E g_S^2
 \ll \frac{V}{A^2 k^2 h}\left(\frac{\log h}L\right)^2
           \int|\widehat\phi(v)|v^2\Psi_v(h)^2\,dv . \tag{10}
$$
确实，将原证明的 $\max_x\|F(x,\cdot)\|_2$ 改为 $\max_x(\sum_S\|F_S(x,\cdot)\|_2^2)^{1/2}$。条件均值仍为压缩，补充坐标上的酉算子仍保范，原证明中 (9) 的分解逐分量成立。低位部分与恒等的算子范数差至多 $4|v|(\log h)\Psi_v(h)/(AkL)$。按 $|\widehat\phi|$ 积分及 Cauchy 不等式即得 (10)。这样只付出一次 $V$，无需对每个 $S$ 分别选取最坏的 $x$。

对 $E_{ip}$ 用 $V\ll k W_{ip}/m$，对 $C_{ijp}$ 用 $V\ll k^2 B^2/m^2$，均由 (5) 得到。后者用 $\Psi_v(h)\le\tau(h)^3$，因为 $1+4a\le(1+a)^3$。由 (3)、(4) 及 (10)，
$$
 \sum_S\mathbf E w_S g_S^2\ll 1/(A^2 k)+o(1).
$$
因而可以取 $\eta=\gamma/32$，并依次选 $\epsilon$ 足够小、$A$ 足够大，使
$$
 \sum_S\mathbf E(1-w_S)g_S^2\ge 4\eta . \tag{11}
$$

## 5. 让频率范围只按 $k$ 线性增长

本节要得到实函数 $f_S$，只使用 $b\le Z^{C_2 k}$ 的频率，满足
$$
 \sum_S\|f_S-H_S\|_2^2\le 4\epsilon^2,\qquad
 \sum_S\mathbf E f_S^4\le (L^{C_3}/m)^k,\qquad
 \|f_S\|_2\le 1 . \tag{12}
$$
对固定 $k$ 可沿用[单项的第四矩证明](DenseEnergy.md#4-大量小素数怎样只付出一次代价)。为允许 $k$ 增长，需要修改最后一步。若直接用原有的 Fejér 均值，小素数部分的误差估计会多出一个 $k$。

先对 $q>Y$ 的坐标作正交投影 $R_>$，保留
$$
 \Omega_>(b)\le d_0=\lceil C_\epsilon k(1+\log u)^2\rceil,\qquad
 \sum_{q>Y}v_q(b)\log q\le C_\epsilon k L .
$$
由 (9) 可使这一步舍去的总平方范数不超过 $\epsilon^2$。对小素数按层级总数 $j=\Omega(b)-\Omega_>(b)$ 乘以 $w^j$，算子记为 $T_w$。令 $\psi(z)=1-(1-z)^{1/100}$，取 $\psi(0)=0$ 的分支。用[单项证明 (6) 至 (8)](DenseEnergy.md#3-直接估计截取若干频率后的四次方)及 (5)，对 $|z|\le1$ 有
$$
 \|T_{\psi(z)} R_> H_S\|_4
 \le 2\cdot 6^{d_0} B_*^{1/2}\|H_S\|_2^{1/2},\qquad
 B_*=(C_1B/m)^{k/2}. \tag{13}
$$
上述四次方不等式只需 $|H_S|\le B_*$，允许 $B_*<1$。

取 $\delta=u^{-4}$，$w_0=1-\delta$，$D_0=\lceil k u^{401}\rceil$。对 (13) 中的函数取 $z=0$ 的 Taylor 多项式，保留到 $D_0$ 次，然后代入
$$
 z=z(w)=1-(1-w)^{100}.
$$
在 $|w-w_0|\le\delta/1000$ 上，$|(1-w)^{100}/\delta^{100}-1|\le (1+1/1000)^{100}-1<1/4$，故 $|z(w)|\le1-\delta^{100}/2$。这里 $\psi(z(w))=w$，在中心成立，再用解析延拓。得到的多项式记为 $P_S(w)$。最后定义
$$
 f_S=\sum_{a=0}^k\frac{\delta^a}{a!} P_S^{(a)}(w_0).
$$
所有运算均按有限维向量逐项进行。因 $\psi(0)=0$，已去掉 $j>D_0$ 的频率。由 $Y^{D_0}\le Z^{2k}$ 可知只用了所要求的周期。

**四次方。** (13) 的右边控制每个 Taylor 系数的四次范数。在上述小圆盘中，求和至多再乘 $2\delta^{-100}$。按 Cauchy 估计，最后一步乘数至多为 $\sum_{a=0}^k1000^a$。这些损失连同 $6^{d_0}$ 在四次方后至多为 $\exp(O_\epsilon(k(1+\log u)^2))$。用 $\sum_S\|H_S\|_2^2\le1$ 和 $(1+\log u)^2=o(u)$ 得 (12) 的第四矩界。

**逼近。** 对每一个 $j$，$\psi(z)^j$ 的 Taylor 系数非负且和为 1。截掉的尾项在小圆盘中绝对值至多 $\exp(-D_0\delta^{100}/2)\le\exp(-ku/2)$。最后一步造成的乘数误差至多
$$
 \left(\sum_{a=0}^k1000^a\right)\exp(-ku/2)=o(1)
$$
且对 $k,j$ 一致。如果不截去尾项，则最后一步的乘数正是
$$
 \sum_{0\le a\le\min(j,k)}
       \binom ja \delta^a(1-\delta)^{j-a}
      =\mathbf P(\operatorname{Bin}(j,\delta)\le k).
$$
它在 $[0,1]$ 内，与 1 相差至多 $j\delta/k$。由 (9)，这部分总平方误差 $\ll u^2\delta=o(1)$。截去尾项后的乘数仍是实数，绝对值至多 $1+o(1)$。若有需要，把所有 $f_S$ 同除以 $1+(\sum_{a=0}^k1000^a)\exp(-ku/2)$，只再产生 $o(1)$ 的总二次范数误差，并保证 $\|f_S\|_2\le\|H_S\|_2$。这就证明了 (12)。

## 6. 一次选定标号，适用于所有区间

由 (11)、(12)，取 $\epsilon$ 足够小，使 $\sum_S\|g_S-f_S\|_2^2\le\eta/2$。设
$$
 a=\eta(m/L^{C_3})^k,\qquad
 V_S=a\big((1-w_S)g_S^2-2(g_S-f_S)^2-a f_S^4\big).
$$
则 $\sum_S\mathbf E V_S\ge 2a\eta$，且逐点有 $V_S\le\mathbf1_{w_S=0}$。后者见 [FourthLocal.lean](FourthLocal.lean)，也可直接由 $(1-a f_S^2)^2\ge0$ 验证。因此至少有 $a\eta$ 个 $S$ 满足
$$
 \mathbf E V_S\ge a\eta/m^k=\eta^2 L^{-C_3 k}.
$$
否则这些 $S$ 合计小于 $a\eta$，其余至多有 $m^k$ 个也合计不超过 $a\eta$，矛盾。

先固定一个这样的 $S$。$g_S,f_S$ 用到的频率的最小周期都不超过 $R=Z^{C_4 k}$，取 $C_4$ 足够大。故各自至多 $R^2$ 个频率，系数绝对值之和至多 $R$。$w_S$ 是至多 $(k+k^2)Z$ 个单类指示函数的和，每个单类的展开系数绝对值之和为 1。$a\le Z^k$，故 $V_S$ 展开后的各项周期及总系数绝对值之和均不超过 $Z^{C_5 k}$。这些周期都整除 $M$。合成 $\theta_S$ 后每项仍以原周期为周期，完整周期的均值也没有改变。对每项直接分成若干完整周期和一段余项，任意连续 $T$ 项的均值与全周期均值之差合计至多
$$
 2Z^{2C_5 k}/T .
$$
由逐点上界，增大常数 $C$ 就得到第 1 节的结论。

## 核验范围

[JointMass.lean](JointMass.lean) 中 `Sieve.joint_mass` 对有限标号集证明 (6)，含半径截断。[JointLabel.lean](JointLabel.lean) 中 `Sieve.label_loss` 证明更改输出标号时 (7) 给出的误差上界。[FourthLocal.lean](FourthLocal.lean) 和 [PeriodCost.lean](PeriodCost.lean) 分别核验逐点四次不等式与单个周期项的余项界。选择规则的概率估计、傅里叶分析及多项式逼近未在 Lean 形式化。
