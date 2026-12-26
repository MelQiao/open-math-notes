# 用乘积平移改进长度界

本篇只处理[原题](README.md)的素数估计。沿用[先前证明](prime.md)第 2、3 节，把第 1 节的指数和换成具有更好参数依赖的估计。方法采用[经典 Vinogradov 平均值递推](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p12-p.pdf#page=11)和 [Korobov 的双和方法](https://arxiv.org/pdf/2001.03380#page=6)。下面为便于检查所有门槛，重新给出所需的粗略版本。这里只是书面推导，尚未经独立复核或 Lean 核验。

**命题。** 对整数 $B\ge10$，若
$$
                    k\ge 2^{10^{28} B^2\lceil\log_2(2B)\rceil},      \tag{1}
$$
则比值为 4 的任何解都满足 $n>k^B$。这把[此前长度门槛](prime.md)中关于 $B$ 的双指数换成了单指数。为避免混淆，以下 $e(z)=\exp(2\pi\mathrm i z)$，其他对数都为自然对数。

## 1. 一个带常数的平均值界

设 $d\ge2,\ X\ge1$ 为整数，$D=d(d+1)/2$。记 $J_s(X)$ 为
$$
           \sum_{i=1}^{s}(x_i^j-y_i^j)=0 \quad (1\le j\le d)
$$
在各变量属于 $[1,X]$ 的整数解数。则对 $s=20d^2$，
$$
           J_s(X)\le \exp(10^6 d^4) X^{2s-D+10^{-8}d^2}.             \tag{2}
$$

对 $s=rd,\ 1\le r\le20d$，归纳证明指数余量为 $\Delta_r=(D-d)(1-1/d)^{r-1}$、常数为 $\exp(100d^4+1000rd^2)$ 的版本。若 $X<\exp(100d^2)$，直接用 $J_s\le X^{2s}$。在 $s=d$ 时由 Newton 恒等式，左边的多重集合唯一确定右边，故 $J_d\le d!X^d$。

设已知 $J_s$ 的结论，求 $J_{s+d}$。写
$$
       f(\boldsymbol\alpha)=\sum_{x=1}^X e\left(\sum_{j=1}^d\alpha_jx^j\right)
$$
并在 $[0,1]^d$ 上积分，则 $J_u=\int |f|^{2u}$。若左边的 $s+d$ 个数中不同的不足 $d$ 个，给左边至多 $X^{d-1}d^{s+d}$ 种选法，再任选右边前 $s$ 项，用 Newton 恒等式补全，贡献至多 $X^{s+d-1}d^{s+d}d!$。目标指数 $2(s+d)-D+\Delta_{r+1}$ 至少为 $s+d$，因为 $D-\Delta_1=d$，以后每步增加至多 $(D-d)/d\le d$。

取 $d^3+1$ 个素数 $X^{1/d}<p\le7X^{1/d}$。这里 $X^{1/d}\ge\exp(100d)$，可用[二项式估计](prime.md#3-找出只在前一段出现的素数)取长度 $\lceil X^{1/d}\rceil$，其误差 $10\log^2 t\sqrt{6t}+10\log t+\log(6t+1)$ 在 $t\ge\exp(100)$ 已小于 $0.3t$。对任意 $d$ 个不同的数，所有两两差的积的绝对值在 1 与 $X^{d(d-1)/2}$ 之间，所以至少一个所取素数使它们模 $p$ 互异。

令 $F_p$ 为 $f^d$ 中只保留模 $p$ 互异元组的和。将左侧指定的 $d$ 项移到前面，按所有位置和素数求上界，余下解数至多
$$
    (s+d)^d\sum_p\left|\int F_p f^s\bar f^{s+d}\right|
       \le (s+d)^d(d^3+1)J_{s+d}^{1/2}
                    \max_p\left(\int |F_p|^2 |f|^{2s}\right)^{1/2}.
$$
第一步使用每次积分实际都在计数。记 $f_\xi$ 为 $f$ 限于模 $p$ 等于 $\xi$ 的项。由 Hölder 不等式，最后的积分至多为
$$
               p^{2s-1}\sum_{\xi\bmod p}\int |F_p|^2|f_\xi|^{2s}.
$$
固定 $\xi$ 及 $F_p$ 对应的左边 $d$ 项。将所有数同时减去 $\xi$，方程不变，右边 $d$ 项的新幂和在第 $j$ 次必须模 $p^j$ 等于指定值。把它们逐个提升为模 $p^d$ 的值共有 $p^{d(d-1)/2}$ 种可能。给定这一整组幂和，模 $p$ 至多有 $d!$ 个解，因为 $p>d$。只需考虑模 $p$ 互异的解，故 Jacobian 行列式为非零的 Vandermonde 行列式乘 $d!$，逐位提升唯一。这就计完了实际整数值，因为 $p^d\ge X$。

剩余的各变量平移后均可除以 $p$，落在长度至多 $\lceil X/p\rceil$ 的同一整数区间。右端给定的幂和差的解数至多为 $J_s(\lceil X/p\rceil)$，用积分乘单位相位后取绝对值即可。于是
$$
        \int |F_p|^2|f|^{2s}\le
                p^{2s+d(d-1)/2}X^d d!\,J_s(\lceil X/p\rceil).
$$
用 $\lceil X/p\rceil\le2X/p$ 及归纳假设，除去常数，剩余
$$
      X^{d+2s-D+\Delta_r}\,p^{d^2-\Delta_r}
      \le 7^{d^2}X^{2(s+d)-D+(1-1/d)\Delta_r}.
$$
若前面不足 $d$ 个不同值的贡献至少为总数一半，就直接用其两倍。否则将 Cauchy 界乘 2 后平方并消掉 $J_{s+d}$。这两个情形的额外常数均至多
$$
  2d^{s+d}d!+4(s+d)^{2d}(d^3+1)^2 d!\,2^{2s}7^{d^2}
                       <\exp(1000d^2).
$$
故归纳成立。最后 $\Delta_{20d}<10^{-8}d^2$，给出 (2)。

## 2. 平移 $uv$ 后的双和

沿[先前指数和的记号](prime.md#1-差分)，取
$$
 \begin{gathered}
       K=\log k,\qquad \delta=10^{-16}/B^2,\qquad
       k^{0.49}\le L\le6k,\qquad I\subseteq(L,2L],\\
       k^{0.3}\le |Z|/L\le k^{B+2},\qquad L^a=|Z|/L .
 \end{gathered}
$$
$I$ 为区间。由 (1) 可用
$$
       K\ge 10^{28} B^2\log(2B),\qquad k^\delta>10^{30}K^{100}.
                                                                    \tag{3}
$$
第二式只需代入第一式的端点，因为 $K/\log K$ 递增。我们证明
$$
                 \left|\sum_{x\in I\cap\mathbb Z} e(Z/x)\right|
                                \le L k^{-4\delta}.                 \tag{4}
$$
若 $a<8$，有 $|Z|/L\le(6k)^8<k^{12}$，用[差分证明](prime.md#1-差分)中 $B=10$ 的版本。那段推理只用该文式 (1) 的两个数值条件，分别由 (3) 和 $4^{33}33!<k^{1/100}$ 保证，且 $2^{-50}>\delta$。

以下 $8\le a<3B$。令
$$
      M=\lfloor L^{1/4}\rfloor,\quad d=\lceil 3a\rceil\le4a,\quad
      s=20d^2,\quad D=d(d+1)/2 .
$$
对每个 $1\le u,v\le M$，把求和自变量移 $uv$，两端的误差合计至多 $2M^2$。对固定 $L<x\le2L$，
$$
           \frac Z{x+uv}=\sum_{j=0}^d\alpha_j(uv)^j+R,\qquad
     \alpha_j=\frac{(-1)^j Z}{x^{j+1}},\qquad
                     |R|\le L^{a-(d+1)/2}\le L^{-a/2}.
$$
记 $\mathbb E$ 为在 $1,\ldots,M$ 均匀取值，置
$$
      T=\mathbb E_{u,v} e\left(\sum_{j=1}^d\alpha_j u^j v^j\right).
$$
对 $2s$ 个独立变量 $v_i$，记 $h_j=\sum_{i=1}^s(v_i^j-v_{s+i}^j)$。每个指定的 $\mathbf h$ 出现的概率至多为 $J_s(M)/M^{2s}$，与第 1 节的相位积分同理。先对外层 $u$ 求平均用 $2s$ 次幂，再对所得 $\mathbf h$ 的平均同样处理，
$$
 |T|^{4s^2}
 \le\mathbb E_{\mathbf h}\left|\mathbb E_u e\left(\sum_j\alpha_j u^j h_j\right)\right|^{2s}
 \le \frac{J_s(M)}{M^{2s}}\sum_{|h_j|\le s M^j}
             \left|\mathbb E_u e\left(\sum_j\alpha_j u^j h_j\right)\right|^{2s}.
$$
最后展开 $u$ 上的次幂，先对 $h_j$ 求几何和，再对 $u$ 的幂和差取一次同样的概率上界。写 $A_j=sM^j$，得
$$
 |T|^{4s^2}\le \left(\frac{J_s(M)}{M^{2s}}\right)^2\prod_{j=1}^d U_j,
 \qquad
 U_j=\sum_{|v|\le A_j}\min\big(2 A_j+1,1/(2\|\alpha_j v\|)\big).
                                                                    \tag{5}
$$
$\|\cdot\|$ 是到整数的距离，距离为零时取第一项。总可用 $U_j\le9 A_j^2$。

若 $3a/2\le j\le7a/4$，可改用
$$
 A_j|\alpha_j|\le s L^{a-3j/4}<1/2,\quad
 A_j^2|\alpha_j|\ge 2^{-3j-1}L^{a-j/2}\ge L^{a/10},\quad
 A_j\ge L^{a/4}.
$$
第一处用 $M\le L^{1/4}$，后两处用 $M\ge L^{1/4}/2$ 及 (3)。这些 $j$ 的非零项可按调和和估计，得
$$
             U_j\le3A_j+(1+\log A_j)/|\alpha_j|
                              \le 9 A_j^2 L^{-a/16}.
$$
这里 $1+\log A_j\le1+\log s+d\log L\le L^{a/40}$。这样的整数 $j$ 至少有 $a/4-1\ge a/8$ 个。将 (2) 代入 (5)，得到
$$
    |T|^{4s^2}\le \exp(2\cdot10^6d^4)(9s^2)^d M^{2\cdot10^{-8}d^2}
                  L^{-a^2/128}\le L^{-a^2/256}.
$$
最后一步可用 $2\cdot10^6d^4+d\log(9s^2)<10^9 a^4$，
$\log L\ge0.49\cdot10^{28}B^2\log(2B)$，$a\le3B$ 和 $M\le L^{1/4}$。故
$$
       |T|\le L^{-1/(104857600 a^2)}\le k^{-8\delta}.
$$
对 $x$ 求和并对平移取均值，原和的绝对值至多
$$
          (L+1)(k^{-8\delta}+2\pi L^{-a/2})+2M^2\le L k^{-4\delta}.
$$
这证明了 (4)。

## 3. 返回两段乘积

现在 (4) 正是[素数估计第 2 节](prime.md#2-从整数和到素数和)需要的输入。那里的卷积分解、双线性和、素数幂误差只用到 (3) 及 $4\delta<1/5$。所以在 $k^2/100\le |Z|\le k^{B+1}$ 上，
$$
                 \left|\sum_{3k<p\le6k}(\log p)e(Z/p)\right|\le10^{-6} k.
$$
按[同文第 3 节](prime.md#3-找出只在前一段出现的素数)的两个三角形函数，若 $n\le k^B$，取 $Z=an+bm$ 的低频项便得到一个 $3k<p\le6k$ 整除前段的乘积而不整除后段乘积，矛盾。该处用到的 $n+1>k^3/32$ 是另行证明的全长度必要条件。命题得证。
