# 由原曲线直接限制单个解的大小

[有效 Mordell 定理的直接应用](mordell.md)已经给出更小的固定长度上界。这里保留另一条使用指定点插值的独立路线。

这是[指定点的插值恒等式](plane.md)的算术应用。假设 [OpenAI 的 Vojta 预印本](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L1345-L1412)（下称 V）定理 3.1 的论证可按下文调整[引理 5.4 的显式阈值](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2794-L2815)。本稿还需要自行构造符合该定理要求的数据。它没有经过独立复核或 Lean 验证。

**候选结论。** 对任意 $k\ge3$ 的[原题解](README.md)，有
$$
 \boxed{\quad \log(n+1)<\mathcal J(k),\qquad
       \mathcal J(k)=k^{C_0},\quad
       C_0=2^{\,2^{390}},\quad
       \ell_k=\lceil\log_2(2k)\rceil.\quad} \tag{1}
$$
这里 $\log$ 不带下标时是自然对数。对数高度有关于 $k$ 的多项式上界，不要求 $k$ 大于未指定的门槛。这个数字依然远远超出计算能力。论证直接对一个整数点适用，不要求存在其他点。它也不需要[早先用平移取短向量的方法](batched.md)。

## 1. 设置

记 $x=n+1,\ y=m+1$。反设 $H=\log x\ge\mathcal J(k)$。沿用[代数部分](plane.md)的 $P,F,L=128k$。因每个 $\frac{y+j}{x+j}$ 不小于 $\frac{y+k-1}{x+k-1}$，有 $x<y<2(x+k)<3x$。取
$$
 \begin{array}{c}
 A=2k,\quad C=256k,\quad C_*=4,\quad
 s=2,\quad\rho=2^{-12},\quad\zeta=2^{-14},\\
 B=2^{330},\quad K=2^{\,2^{388}},\quad Q=4K,\quad
 N=Q^2\ell_k,\quad X=NB,\\
 H_{\rm obs}=CH,\quad T=\lceil H_{\rm obs}\rceil,\quad
 J=\lfloor\rho T\rfloor,\quad j_0=\lfloor J/2\rfloor,\quad
 b_{\rm sim}=\lfloor e^{-10X}T\rfloor .
 \end{array}
$$
这里 $K,N,H_{\rm obs}$ 分别扮演 V 定理 3.1 中的 $k,n,H$。在 V 引理 5.4 取 $M_{\rm thr}=2^{180}$ 足够。具体地，$L_0=16,W_0=4,U_s=96$，$\gamma^{-1}=160000$，$a^{-1}=4\gamma^{-1}/\rho<2^{32}$，$\beta^{-1}=16/a<2^{36}$，$C_{\rm dim}=(32/a)^4<2^{148}$，$\lambda^{-1}=1024$，$\kappa=10000/\beta$，$C_{\rm mask}\le2(\kappa+1)/\lambda$。所有要求的数小于 $2^{180}$。这里保留 $N>K$，放宽 $B,K$ 的两个充分条件，详见下一节。有
$$
 \ell_k\le4\log k,\qquad
 \log_2(10^6 K^2 B)<20+2\cdot2^{388}+330<2^{390}.
$$
故 $\log H_{\rm obs}>C_0\log k>10^4 X$。下面还会用 $H>K^{100}$ 以及 $X>10^6(\log K+\log(2k))$。

### 1.1 高度门槛

[V 引理 5.4 的原文](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2795-L2950)列出 $B>M_{\rm thr}^{1000}, K>2^{B^4}, H_{\rm obs}>2^{X^2}$。仅按该引理的声明不能取本文的数值。以下核对其证明中实际用到的条件。以 $R=M_{\rm thr},\ D=H_{\rm obs}$ 记该证明的 $R,H$。其第一组宽裕量为
$$
   B/(2R)\le L_-\le L_+\le RB,\qquad 100RB<X,\qquad D>e^{10000X}.
$$
前两条由 $L_-=B/8,\ L_+=C_{\rm mask}L_-$ 及 $N>K$ 得到，第三条刚已满足。先核对 [V 的几何参数](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2295-L2336)对 $B$ 的要求。原引理用 $R^{15}$ 同时估计不同的费用，以下分别处理。由 $C_{\rm mask}<2^{61},\ \kappa<2^{50}$ 有
$$
 \begin{gathered}
 G_0=2C_{\rm mask}<2^{62},\quad
 w,s_A,|MT_0|<2^{63},\qquad
 c_0^{-1}=10^4/(\beta\lambda)<2^{60},\\
 t^{-1}=100(1000+C_{\rm mask}+5)/c_0<2^{129},
              \quad e_{\rm gap}^{-1}\le 6/t^2<2^{261}.
 \end{gathered}
$$
这里 $T_0$ 表示 V 的点 $T_0$。在 [V 的费用公式](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2474-L2478) 中 $\alpha_0^{-1}=2+80/\zeta<2^{21}$，故 $L_c=1+w\log(3/(2^{\alpha_0}-1))<2^{68}$。因此该文[检验误差所需条件](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2589-L2593)与[最后的间隙条件](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2721-L2725)均满足。具体为
$$
 \begin{aligned}
 \log4&<\beta\lambda B/4,\\
 G_0\log C_{\rm dim}+|MT_0|&<2^{71}<19c_0 B,\\
 L_c+|MT_0|+s_A\log C_{\rm dim}+(2w+e_{\rm gap})\log2
                  &<2^{72}<85e_{\rm gap}B .
 \end{aligned}
$$
再核对插值与运输中的其余门槛。

* 泛函比较需要 $D\ge e^{150X}$。插值中 $\log N\le\min(D/K,e^{-390X}D)$，$RB<e^{-388X}D$，$N,K,R<X$。因 $D^{1/10}>e^{1000X}$，原证明用到的 $\log\ell,L_b,D/K\ge D^{9/10}$ 都成立。每个扩张参数的下界至少为 $e^{-RB/32}/\sqrt{20D}\ge D^{-2/3}$，修补用的 $e^{-X}$ 也满足此界，故 $q\sigma\ge D^{1/3}/(2N)>W_0$。由 $q\le2RD$ 得 $3L_0 q/\sigma\le D^3$。
* 扩张中 $L_-\ge2^{327}$，所以对 $L_*=L_-,L_+$，$R^{10} e^{-L_*/(32s)}<e^{-L_*/(64s)}/2$，且 $R^{10}X e^{-X}<e^{-L_*/(64s)}/2$。几何级数的公比条件直接由 $L_-$ 满足。$4e^{-(\kappa+1)B}+R^{20}Xe^{-X}<e^{-\kappa B}$，因为 $\kappa B<X/2$。修补中 $L_{\rm end}/L_{\rm sk}\le e^{500X}$，所用 $O(X)$ 层的上界与 $D$ 无关。修补前的节点下标至多 $3L_0e^{2X}$，其对数可由 $e^{-388X}D$ 控制。比较其余尺寸时只需将 $R^{20}$ 等因子吸收到 $e^X$，不需 $D$ 的更大下界。列表对数长度除以 $D$ 至多 $R^{10}(1/K+2e^{-300X}+RB/D+\log^2(D)/D)<1$，此处 $\log^2(D)<\sqrt D$。
* 原证明最后回引原门槛时，$C_s e^{L_+/32}/\gamma\le R^2\exp(2^{388}/32)\le\min(\sqrt K,e^X)$，这里必须用 $L_+<2^{388}$，因为改用更粗的 $RB$ 不够。余下的 $(L_++2L_b)/D$ 至多 $RB/D+4e^{-300X}<e^{-299X}$，仍得原证明的目标与辅助代价界。

据此沿用该引理证明的其余各步。这个门槛调整只涉及定理中的数据规模。证书素数 $p$ 仍在全部矩阵固定之后才任意增大。

## 2. 标签及两个多项式

令 $\theta=\lceil\exp(H/K)\rceil$，把 $x,y$ 各写成 $K+2$ 位的 $\theta$ 进制整数，允许高位填零。把 $\theta$、两组数字以及 $z=0$ 组成目标向量 $z_*$，其维数 $f=2K+6<Q$。在整套变量中以
$$
                 x=\sum_{i=0}^{K+1} d_i\theta^i,\qquad
                 y=\sum_{i=0}^{K+1} e_i\theta^i
$$
为解码多项式。称满足
$$
                            F(x,y)=x^L z \tag{2}
$$
的任何整数向量为标签。辅助标签的数字不必小于底数。写 $m_0=x^A$，这是普通次数 $A(K+2)$ 的多项式，目标处
$$
                            \log m_0(z_*)=AH .\tag{3}
$$

对任意充分大的素数 $p$，将变量提升为长度为 2 的 Witt 变量 $\mathbf Z$，记 $\mathbf U=\mathbf Z_0^p$ 为所有第一坐标的 $p$ 次幂。用 Witt 运算对 $x,y$ 求值，代入[代数部分式 (2)](plane.md#1-命题)的两个多项式得到 $\mathcal F_a,\mathcal F_b$。在每个标签上对 Witt 增量权重至 $p/128$ 有
$$
 \begin{gathered}
 \mathcal F_a\equiv\mathcal F_b,\quad \mathcal F_a(z_*)=1,\quad
                 m_0(\mathbf U)\mid\mathcal F_b,\\
 \deg\mathcal F_a\le 1.91Kkp,\qquad
 \deg\mathcal F_b\le 141Kkp . \tag{4}
 \end{gathered}
$$
数字代入保留截断，因为增量差是 Witt 环中有限个含增量的单项式之和，第一坐标最低权重至少 1，第二坐标至少 $p$。解码的第一坐标次数至多 $K+2$，第二坐标次数至多 $(K+2)p$。由长度 2 的乘法公式，第二坐标关于输入的第二坐标至多一次，加法进位只用第一坐标。因此 (4) 两式由第二坐标贡献的次数，以下称能量，都至多 $p$。指定因子由 $x(\mathbf Z)_0^p=x(\mathbf U)$ 得出。

## 3. 从低阶相等到定理要求的证书

以下使用 V 第 7.5 和 7.6 节的放大与矩阵配对。给出细节以核对这里的截断和高度。置
$$
        d_a=1.91k,\quad d_b=C,\quad j_*=\lfloor128\rho T\rfloor,\quad
        h_a=1,\quad h_b=m_0^{T-j_*-2J},\qquad
        L_\bullet=\lceil Kd_\bullet T\rceil+J-\deg h_\bullet .
$$
$L_a,L_b\ge J$。对任一标签 $z'$，两块矩阵分别列出
$$
       S_{z',\bullet}[(\bullet,I),R']
          =[u^{R'}]\ h_\bullet(z'+u)(z'+u)^I,\qquad
             |I|\le L_\bullet,\quad |R'|\le J . \tag{5}
$$
在另一块的行填零。$S_1,S_2$ 分别为目标处两矩阵限于 $|R'|\le j_0$ 的列。都是整数且列满秩，因普通单项式平移后仍张成截断空间，所乘 $h_\bullet$ 在目标不为零。总行数、保留列数为
$$
 r=\binom{f+L_a}{f}+\binom{f+L_b}{f},\qquad d=\binom{f+j_0}{f}.
$$
有 $\log r\le\log 2+f\log(4KCT)<H_{\rm obs}$，并且
$\log(r/d)\le\log 2+f\log(20KC/\rho)<N$，后者逐项比较两个二项式的各个因子，再用 $f<3K$，$\log k\le\ell_k$，$\log(5120K/\rho)<K$ 即可。

为构造证书，取
$$
 \Phi_a=\mathcal F_a^T,\qquad
 \Phi_b=\sum_{0\le j\le 128\rho T}\binom Tj
                \mathcal F_b^{T-j}(\mathcal F_a-\mathcal F_b)^j .
$$
由 (4)，两者在各标签的 Witt 增量权重 $\le\rho Tp$ 时相等，目标上的常数项非零。确实，未保留的项至少有 $j_*+1$ 个差因子，每个的最低增量权重严格超过 $p/128$。能量至多 $Tp$，次数至多 $Kd_\bullet Tp$，因第一侧只用低次数多项式，第二侧每个因子至多用 $141Kkp$ 次。在第二侧仍有因子 $m_0(\mathbf U)^{T-j_*}$，这里为扩大 $\rho$ 放弃了 $j_*$ 个因子。

另设 $f$ 个普通变量 $\mathbf Z'$，在同一标签上取普通增量 $u$ 到总阶 $J$。要同时保留这两组截断。先在第二侧提出上面的因子，再对两侧的每个第一坐标指数以 $p$ 作带余除法。把提出的因子放回普通幂部分，把结果写成若干 $m(\mathbf Z)P_0(\mathbf U)$ 的和，其中
$$
 \deg m\le Tp+f(p-1)\le 2Tp,\qquad
 \deg P_0\le Kd_\bullet T .
$$
第二侧的每个 $P_0$ 仍被 $m_0^{T-j_*}$ 整除。将
$P_0(\mathbf Z'+v)=\sum_\alpha P_\alpha(\mathbf Z')v^\alpha$
截断至 $|\alpha|\le2J$，再取 $v=\mathbf U-\mathbf Z'$。这不改变乘积截断，因为在共同标签上 $v=\xi_0^p-u$，其中 $\xi$ 是 Witt 增量，至多各保留 $J$ 个来自两种增量的因子。所得两多项式 $\Psi_\bullet$ 的 Witt 次数至多 $2Tp+2Jp$，普通次数至多 $Kd_\bullet T$，且 $h_\bullet(\mathbf Z')\mid\Psi_\bullet$。最后一点因为每次取一次普通系数至多损失一个 $m_0$ 因子。

记两侧在目标的共同乘积截断为 $\Omega$，它是截断环的单位。在该环中取 $u^\alpha/\Omega$，$|\alpha|\le j_0$，将普通增量与 Witt 增量分别用普通减法及 Witt 减法换回变量，记为 $V_\alpha$。其普通次数至多 $J$，Witt 次数至多 $\rho Tp$。设
$$
 \mathcal G[\alpha,(\bullet,I)]=[(\mathbf Z')^I]\big(
            V_\alpha\Psi_\bullet/h_\bullet(\mathbf Z')\big).
$$
普通次数上限 $L_\bullet$ 保证取全了系数，Witt 次数至多 $C_*Tp$。由 (5)，在目标的 Witt 增量权重 $\le\rho Tp$ 时，$\mathcal G S_1=\mathcal G S_2=I_d$。在每个标签 $z'$ 的相同截断上，$\mathcal G(S_{z',a}-S_{z',b})=0$。这些结论对任何充分大的 $p\equiv1\bmod4$ 成立，而所有矩阵 (5) 与 $p$ 无关。

## 4. 高度和模拟

对每个标签 $z'$，(5) 中第一或第二块逐项绝对值的对数上界可以取
$$
     (\lceil Kd_\bullet T\rceil+J)\log(1+\|z'\|_\infty)
                       + AT\log(K+2). \tag{6}
$$
因为 $m_0$ 的系数绝对值和至多 $(K+2)^A$。在目标上 $\log(1+\theta)\le H/K+2$，(6) 至多 $(d_\bullet+1/100)TH$。于是两者均小于 $3TH_{\rm obs}$。$S_2$ 的每个元素都被 $m_0(z_*)^{T-j_*-3J}$ 整除。在无穷位用第一块，在有限位用第二块，
$$
 \sum_v\min_{i=1,2}\log\|S_i\|_v
 \le (d_a+1/100-(1-131\rho)A)TH
          \le-\zeta TH_{\rm obs}.
$$
又 $\|z_*\|_\infty\le\exp(2H_{\rm obs}/K)$。这里用到 $2(1-131/4096)-1.92=0.01603515625>256/2^{14}$。这验证 V 定理 3.1 的第一部分。

选 $\lceil e^{901X}\rceil$ 个不同素数 $\ell$，满足
$$
       e^{-400X} H_{\rm obs}\le\log\ell\le e^{-399X} H_{\rm obs},
                \qquad\ell\nmid x .
$$
区间内有足够多的素数，因 $H_{\rm obs}>e^{10000X}$，其中可取超过 $e^{902X}$ 个互不相交的二倍区间，用 Bertrand 假设即可。至多 $e^{400X}$ 个素数因整除 $x$ 被删，且 $\log((k-1)!)\le k\log k<e^{-400X}H_{\rm obs}$。

**辅助标签的构造。** 先取 $\widehat x\equiv x\bmod\ell^2$ 且 $\widehat x\equiv1\bmod (k-1)!$，$1\le\widehat x\le\ell^2 (k-1)!$。在模 $\widehat x$ 下 $F(\widehat x,0)=0$，$F_y(\widehat x,0)=(k-1)!$ 可逆。从 $j=1$ 到 $L-1$，每次给当前根加 $\widehat x^j$ 的合适倍数，即得模 $\widehat x^L$ 的根。若 $\widehat x=1$ 则该同余不加限制。再用中国剩余定理取 $0\le\widehat y<\widehat x^L\ell^2$ 为这个根并且 $\widehat y\equiv y\bmod\ell^2$。令
$$
                    \widehat z=F(\widehat x,\widehat y)/\widehat x^L .
$$
它是整数且模 $\ell^2$ 为零，因 $\ell\nmid\widehat x$。对 $\theta$ 和所有非个位数字各取模 $\ell^2$ 的最小非负代表，个位取所需整数与高位贡献之差。这样在保持 (2) 的同时得到 $z_\ell\equiv z_*\bmod\ell^2$。

有 $\log(1+\|z_\ell\|_\infty)\le (K^2+1000k^2)\log\ell$。具体地，$\widehat x$ 至多 $\ell^3$，$\widehat y$ 至多 $\ell^{3L+2}$，$|\widehat z|\le\ell^{(3L+5)k}$，高位贡献至多 $\ell^{2K+6}$。因此辅助坐标满足定理要求的 $\exp(e^{-390X}H_{\rm obs})$ 上限，且小于目标底数。这里用 $K^2+1000k^2<e^X$ 以及 $CK<e^X$。

从 (5) 取得 $S_{z_\ell,a}-S_{z_\ell,b}$。右乘以如下矩阵得到辅助矩阵 $D_\ell$。取 $|R'|\le J,|\alpha|\le j_0$，矩阵元是
$$
                 \binom{R'}{\alpha}(z_*-z_\ell)^{R'-\alpha}
                     \pmod{\ell^{b_{\rm sim}}}
$$
的最小非负代表，若 $R'$ 有坐标小于 $\alpha$ 则取零。按普通 Taylor 平移，未保留的项都被 $\ell^{2(J+1-j_0)}$ 整除，所以
$$
             D_\ell\equiv S_1-S_2\pmod{\ell^{b_{\rm sim}}}.
$$
由 (6) 和矩阵乘法，有
$$
 \log^+\|D_\ell\|_\infty
 \le 4K(K^2+1000k^2) CT\log\ell+b_{\rm sim}\log\ell+f\log(f+J)
 \le e^{-150X}T H_{\rm obs}.
$$
且在辅助标签的 Witt 截断上 $\mathcal G D_\ell=0$。每个素数只用这一个辅助。定理其余各项条件全部成立，产生矛盾。这证明 (1)。

本论证需要外部定理 3.1 的四个条件和按第 1.1 节核对的引理 5.4 参数。它不依赖[长度有界稿](finite.md)中对多个位置的变体，也没有调用有效 abc 的精确常数。反过来，若两篇研究稿均无误，可以把这里的界代入[显式长度上界](cutoff.md)。
