# 用剩余权重的平方根寻找短区间中的可行下标

设有 $m_0\le Z$ 个禁用同余类，$Z\ge2$，
$$
 E_i=\{t:t\equiv b_i\bmod k_i\},\qquad 1\le k_i\le Z .
$$
记 $M=\operatorname{lcm}_i k_i$，$\mathbf E$ 是模 $M$ 的均匀均值，$\mathbf E_T$ 是任意连续 $T$ 个整数上的均值，$w=\sum_i\mathbf1_{E_i}$。本页给出一条有限筛法。所用 Fourier 投影 $\Delta_b$ 的定义见[按最小周期分解](WeightedSieve.md#2-频率的最小周期)，本页不需要那里的随机限制引理。

[完整周期的密度法](WeightedSieve.md)先估计避开所有禁类的点占多少，再把这个比例传递到较短的区间。这里从逐步分配下标时留下来的权重出发，直接找一个可用下标。代价是没有给出同样好的通过比例，优点是区间更短。

## 1. 允许使用的权重

把每个素数幂 $p^J\parallel M$ 看成一个坐标。取某些坐标先一起均匀选定，剩下的逐个引入。将各条件分为三部分。

* 初始条件只涉及一开始选定的坐标，命中就删除。
* 中间条件在所用的最后一个素坐标 $q$ 引入时判定。固定旧坐标后，记在新坐标上这些条件实际禁止的比例为 $b_q$，取并集，重叠只算一次。先均匀取新坐标，删除禁止的值，再将其余点的密度乘以
$$
 c_q=(1-\min(b_q,\rho_q))^{-1},\qquad 0\le \rho_q\le1/2 .
$$
阈值 $\rho_q$ 预先给定。
* 最后处理的条件只删除命中点。

任一步都不增加总质量，因为 $(1-b_q)c_q\le1$。若以前采用的是禁止比例之和超过阈值就整点舍弃的规则，这个操作可以保留更多质量。对原来没有舍弃的旧坐标，它给出同样的倍率。

在完整周期上定义
$$
 \mu(t)=\mathbf1_{w(t)=0}\prod_q c_q(t),\qquad
 h(t)=\sqrt{\mu(t)},\qquad
 W(k)=\prod_{\substack{q\mid k\\ q\ {\rm 逐个引入}}}(1-\rho_q)^{-1}.
$$
$\mu$ 是相对均匀测度的密度，$c_q(t)$ 只看 $q$ 以前的坐标。对 $k\mid M$ 及任意非负的模 $k$ 函数 $V$，
$$
 \mathbf E\mu V\le W(k)\mathbf E V. \tag{1}
$$
这是逐坐标分配的直接结果。在 $q\mid k$ 处，对指定的低位类，至多比均匀分配多一个 $(1-\rho_q)^{-1}$ 的因子，其余坐标的总质量不增加。先应用于单一类后相加即可。

## 2. 短区间定理

令 $L=\log Z$，对 $v\in\mathbb R$ 定义
$$
 \Psi_v(k)=\prod_{p^a\parallel k}
 \left(1+4a\min(1,|v|\log p/L)\right),\qquad
 \mathcal B_v=\sum_i \frac{W(k_i)\Psi_v(k_i)^2}{k_i}\frac{\log k_i}L . \tag{2}
$$
固定实值偶函数 $\phi\in C^\infty_c(\mathbb R)$，取值在 $[0,1]$，支撑在 $[-1,1]$ 且在 $[-1/2,1/2]$ 上等于 1。记 $\widehat\phi$ 为使 $\phi(s)=\int_{\mathbb R}\widehat\phi(v)e^{ivs}\,dv$ 的 Fourier 变换。它比任意固定次幂的倒数衰减得更快，分部积分即可。

**定理。** 若有固定常数 $\gamma>0,\ C_0>0$，使得
$$
 \mathbf E\mu\ge\gamma,\qquad
 \mathcal B_0 +\int_{\mathbb R}|\widehat\phi(v)|v^2\mathcal B_v\,dv\le C_0, \tag{3}
$$
则有只依赖 $\gamma,C_0,\phi$ 的常数 $C$，使**任意连续 $\lceil Z^C\rceil$ 个整数中都有避开全部禁类的整数**。

与通常的禁用比例总和相比，(2) 对每个类还乘了 $\log k_i/\log Z$。这能区分小周期和大周期。例如在模素数的各一个禁类上，$\sum_{p\le Z}1/p$ 逐渐增大，而 $\sum_{p\le Z}\log p/(p\log Z)$ 有界。

## 3. 改动一个坐标的代价

对 $p^J\parallel M,\ 1\le j\le J$，均匀选 $t$ 后，只在模 $p^J$ 的坐标保留低 $j-1$ 位，重新独立均匀抽取该坐标的较高位，其余坐标不变。记所得下标为 $t'$。这个抽取等于在相应的低位条件下取两次独立样本，故
$$
 \frac12\mathbf E (h(t)-h(t'))^2
 =\sum_{b:\ p^j\mid b}\|\Delta_b h\|_2^2. \tag{4}
$$
右边是减去条件均值后的平方范数，由第 1 节所指的正交分解得到。

上式左边不超过 $\mathbf E(\mu(t)-\mu(t'))_+$，因为 $(\sqrt x-\sqrt y)^2\le |x-y|$ 且抽取是对称的。记 $I_{p,j}=\{i:p^j\mid k_i\}$。我们证明
$$
 \mathbf E(\mu(t)-\mu(t'))_+\le5\sum_{i\in I_{p,j}} W(k_i)/k_i. \tag{5}
$$
只需考虑 $\mu(t)>\mu(t')$。若 $\mu(t')=0$，必有 $I_{p,j}$ 中的某一条件在 $t'$ 命中。若 $\mu(t')>0$，则
$$
 \mu(t)-\mu(t')\le
 \mu(t)\log\frac{\mu(t)}{\mu(t')}
 \le 2\mu(t)\sum_q |b_q(t)-b_q(t')| .
$$
最后用了 $b\mapsto-\log(1-\min(b,\rho_q))$ 的 Lipschitz 常数至多为 2。若一个中间条件 $i$ 在 $q$ 处判定，记其单独禁止比例为 $v_i(t)$。两个并集之差至多为改变了的各集合的对称差之和，于是
$$
 \sum_q |b_q(t)-b_q(t')|
 \le \sum_{\substack{i\in I_{p,j}\\ i\text{ 是中间条件}}}
       (v_i(t)+v_i(t')) .
$$
$\mathbf1_{E_i}$、$v_i$ 均只依赖模 $k_i$，均匀均值为 $1/k_i$。它们在 $t'$ 处的值给定 $t$ 后的期望也满足这两个条件，因为重抽保持均匀分布，依赖的旧数位仍在模 $k_i$ 之内。故各项乘 $\mu(t)$ 后均值至多 $W(k_i)/k_i$，由 (1) 得 (5)。

将 (4)、(5) 乘 $\log p$，对 $p,j$ 求和，得到
$$
 \boxed{\quad\sum_{b\mid M}(\log b)\|\Delta_b h\|_2^2\le 5L\mathcal B_0 .\quad} \tag{6}
$$
这个估计针对已分配的质量。它不需要预先知道原先均匀抽取时的通过比例。

## 4. 截去大周期以后，每个被禁的类上剩下多少

取固定的 $A\ge1$，$D=Z^A$，定义实函数
$$
 g=\sum_{b\mid M}\phi\!\left(\frac{\log b}{AL}\right)\Delta_b h .
$$
只用了最小周期不超过 $D$ 的频率。由 (6)，
$$
 1\ge\|g\|_2^2\ge\|h\|_2^2-10\mathcal B_0/A . \tag{7}
$$
下面证明
$$
 \mathbf E w g^2
 \le\frac{16\|\widehat\phi\|_1}{A^2}
       \int_{\mathbb R}|\widehat\phi(v)|v^2\mathcal B_v\,dv . \tag{8}
$$
这一步需要保证一大批禁类相交时误差仍然小。

固定第 $i$ 个类，记 $k=k_i,\ a_p=v_p(k)$。按[两个数位组](WeightedSieve.md#4-固定一个命中条件后的误差)把低 $a_p$ 位记入 $x$，其余高位记入 $y$。$x$ 有 $k$ 种取值，第 $i$ 个类指定 $x=x_0$。设
$$
 \|F\|_*=\max_x\|F(x,\cdot)\|_{2,y}.
$$
由 (1) 对每一个 $x$ 的单一类应用，$\|h\|_*\le\sqrt{W(k)}$。另有 $h(x_0,\cdot)=0$。

令 $U_v$ 在原空间每个投影 $\Delta_b$ 上的乘数为 $e^{iv\log b/(AL)}$。对数位组 $x$ 中 $p\mid k$ 的坐标，令
$$
 U_{p,v}=\sum_{j=0}^{a_p}e^{ij\theta_p}\Delta^x_{p,j},\qquad
 \theta_p=v\log p/(AL).
$$
在 $y$ 中，令 $P_p$ 表示对 $p$ 坐标取平均，相应坐标为空时就是恒等。由[联合投影公式 (6)](WeightedSieve.md#4-固定一个命中条件后的误差)，有精确分解
$$
 U_v=V_v\prod_{p\mid k}\left(1+(U_{p,v}-1)P_p\right), \tag{9}
$$
其中 1 表示恒等算子，$V_v$ 只作用在 $y$ 上，在 $\Delta_c^y$ 上的乘数为
$$
 \exp\left(\frac{iv}{AL}\log\bigg(c\prod_{p\mid c}p^{a_p}\bigg)\right).
$$
确实，$p\mid c$ 时高位投影已经决定了该素数处的最小周期，$P_p$ 为零。$p\nmid c$ 时才需要使用低位的频率。$V_v$ 在每个 $x$ 上都保持 $y$ 的二次范数。

$P_p$ 在 $\|\cdot\|_*$ 下为压缩算子。$x$ 中对某些数位的条件平均也是压缩算子，因为它取 $L^2_y$ 向量的平均。把 $\Delta^x_{p,j}$ 写成两个条件平均之差，望远镜求和给出
$$
 U_{p,v}-1=(e^{ia_p\theta_p}-1)1+
    \sum_{j=0}^{a_p-1}(e^{ij\theta_p}-e^{i(j+1)\theta_p})\mathcal E^x_{p,j}.
$$
所以 $\|(U_{p,v}-1)P_p\|_{*\to *}\le B_p:=4a_p\min(1,|\theta_p|)$。将 (9) 中的乘积减去恒等算子再展开，其范数至多
$$
 \prod_{p\mid k}(1+B_p)-1
 \le\left(\sum_{p\mid k}B_p\right)\prod_{p\mid k}(1+B_p)
 \le\frac{4|v|\log k}{AL}\Psi_v(k).
$$
而 $(V_v h)(x_0,\cdot)=0$。故
$$
 \|(U_v h)(x_0,\cdot)\|_{2,y}
 \le\frac{4|v|\log k}{AL}\Psi_v(k)\sqrt{W(k)} .
$$
由 Fourier 反演，$g=\int\widehat\phi(v) U_v h\,dv$。用三角不等式和 Cauchy 不等式，在上式平方后按 $|\widehat\phi|$ 积分，得到
$$
 \mathbf E\mathbf1_{E_i} g^2
 \le \frac{16\|\widehat\phi\|_1}{A^2}
   \frac{W(k)}k\left(\frac{\log k}L\right)^2
   \int |\widehat\phi(v)|v^2\Psi_v(k)^2\,dv .
$$
由于 $0\le\log k/L\le1$，对所有 $i$ 相加即得 (8)。

## 5. 在短区间上检验

按 (3) 取足够大的固定 $A$，由 (7)、(8) 有
$$
 \mathbf E(1-w)g^2\ge\gamma/2 .
$$
展开 $g$ 为加法特征标，其中至多 $D^2$ 项，系数绝对值和至多 $D$，因为 $\|g\|_2\le1$。$g^2$ 展开后每项的周期至多 $D^2$，系数绝对值和至多 $D^2$。再乘一个禁用类的指示函数，周期至多 $ZD^2$。根据[逐项的周期误差界](PeriodCost.lean)，取实部后有
$$
 |(\mathbf E_T-\mathbf E)(1-w)g^2|\le 2(1+m_0Z)D^4/T .
$$
用 $m_0\le Z$ 及充分大的固定 $C$，在 $T\ge Z^C$ 时可使上式小于 $\gamma/2$。于是区间内至少有一个点满足 $(1-w)g^2>0$。命中次数是非负整数，故此点避开全部禁类。


## Lean 核验范围

[两个逐点不等式](CappedMass.lean)给出两个保留点之间由截断归一化引起的密度差上界 `Sieve.capped_loss`，以及平方根差的平方上界 `Sieve.root_loss`。[短区间检验](EnergyTest.lean)中的 `Sieve.energy_test` 从有限周期分解和全周期均值超过误差的条件推出，任意给定起点的区间里有下标的命中次数为零。[整数商的结论](WeightedAvoid.lean)可用 `Sieve.rough_quotient` 接上。傅里叶分解、能量估计和下面[数论应用](PowerGiant.md)所需的解析估计仍是纸面证明。
