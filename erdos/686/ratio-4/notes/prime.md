# 起点超过任意指定次幂的显式门槛

这里给[距离下界](gap.md)另一个证明。它只需要一个较弱的增长率，目的是给出没有隐藏常数的门槛。以下为书面推导，未经 Lean 核验。

**命题。** 设整数 $B\ge10$。若
$$
                 k\ge 2^{\,2^{4B+100}} ,
$$
则[比值为 4 的问题](README.md)中每一组解都满足 $n>k^B$。

## 1. 差分

写 $K=\log k,\ \delta=2^{-3B-20}$，$e(t)=\exp(2\pi\mathrm i t)$。下面反复用
$$
  k^\delta>10^{30}K^{100},\qquad
   4^{3B+3}(3B+3)!<k^{1/100}. \tag{1}
$$
核对时 $K\ge2^{4B+99}$，$\delta K\ge 2^{B+79}$。在端点将对数取到 (1) 中比较即可，之后 $K/\log K$ 递增。具体地在 $K=2^{4B+99}$，第一式右侧的对数至多 $70+100(4B+99)$，第二式左侧对数至多 $(3B+3)\log(12B+12)$。

令 $k^{0.49}\le L\le6k$，$I\subseteq(L,2L]$ 是任意区间，$k^{0.3}\le D=|Z|/L\le k^{B+2}$。则
$$
                 \left|\sum_{x\in I\cap\mathbb Z} e(Z/x)\right|\le L k^{-4\delta}.
                 \tag{2}
$$
为证它，取最小的正整数 $r$ 使 $D(k^{0.05}/L)^r\le k^{0.2}$，故 $r\le3B$。写
$$
 J=L(k^{0.2}/D)^{1/r},\quad U=\lfloor J\rfloor,\quad
 \nu=1/(20r),\quad k^{0.05}\le J\le L .
$$
称 $1\le u<U$ 且 $u\ge J k^{-\nu}$ 的差分步长为好步长。

连续用 $r$ 个好步长作前向差分。从 $f(x)=Z/x$ 得到的相位 $g=\Delta_{u_r}\cdots\Delta_{u_1}f$ 在所有移位仍在原区间的交集上有单调导数，且
$$
 \frac{k^{0.15}}{2^{r+2}L}
  \le |g'(x)|\le\frac{(r+1)!\,k^{0.2}}L<1/2.
$$
因为 $g'$ 是 $f^{(r+1)}$ 在对应步长盒上的积分，所有自变量都在 $[L,2L]$，且 $D(J/L)^r=k^{0.2}$。若单调导数的绝对值在 $[\lambda,1/2]$，对应整数指数和至多 $4/\lambda$。确实，可取正导数，对相邻相位差 $t_j$ 用 $e(g(j))=(e(g(j+1))-e(g(j)))/(e(t_j)-1)$。分部求和，端项和变差用 $(e(t)-1)^{-1}=-1/2-(\mathrm i/2)\cot(\pi t)$ 及单调性估计，最后补一个端点即可。故第 $r$ 层指数和除以 $L$ 不超过 $k^{-0.1}$。

设 $A_j$ 是用 $j$ 个好步长后各区间上指数和绝对值除以 $L$ 的上确界。把一串 $z_x$ 零延拓，对 $\sum_{u=1}^U z_{x+u}$ 用 Cauchy 不等式。因支撑长度至多 $L+1$，平方展开后有
$$
 \left|\sum_x z_x\right|^2
 \le \frac{3L}{U^2}\left(U(2L)+2\sum_{u=1}^{U-1}(U-u)
                         \left|\sum_x z_{x+u}\overline{z_x}\right|\right).
$$
坏步长不超过 $J k^{-\nu}$，每个内和至多 $2L$。因 $U\ge J/2$，有
$$
             A_j^2\le 40(k^{-\nu}+A_{j+1}).
$$
从 $A_r\le k^{-0.1}$ 反推 $A_0\le 100 k^{-\nu/2^r}$。由 $r\le3B$ 可稍微收紧为 $r\le\lceil(B+1.8)/0.44\rceil\le 2.5B+4$，从而 $\nu/2^r\ge8\delta$，用 (1) 得 (2)。

## 2. 从整数和到素数和

对 $k^2/100\le|Z|\le k^{B+1}$，有
$$
        \left|\sum_{3k<p\le6k}(\log p)e(Z/p)\right|\le 10^{-6} k . \tag{3}
$$
这里 $p$ 只取素数。先改用 von Mangoldt 函数 $\Lambda$ 对整数求和。令 $V=\lfloor k^{1/5}\rfloor$，下标 $\le,>$ 指在 $V$ 截断。以 $*$ 指 Dirichlet 卷积，$\mathbf1$ 表示常值 1，$\mu$ 为 Möbius 函数。由 $\log=\mathbf1*\Lambda,\ \mu*\mathbf1$ 为卷积单位，得
$$
  \Lambda=\mu_{\le}*\log+\Lambda_{\le}
                -\mu_{\le}*\Lambda_{\le}*\mathbf1+(\mu_>*\mathbf1)*\Lambda_>.
$$
第二项在区间为零。第一、三项先固定外变量 $d\le V^2$，其系数绝对值至多 $1+\log d$，内和长尺度 $L=3k/d$，相位 $(Z/d)/x$，有 $D=|Z|/(3k)$。可用 (2)，第一项中的对数权用分部求和多花至多 $4K$。故两项合计至多 $200 K^3 k^{1-4\delta}$。

最后一项按两变量分成 $x\in(L,2L],\ y\in(M,2M]$ 的块，从 $V$ 起每次翻倍。交换次序使 $M\le L$，只计与 $3k<xy\le6k$ 相交的块。于是
$$
  V\le M\le\sqrt{6k},\qquad 3k/4<LM\le6k,\qquad L\ge k^{0.49}.
$$
写系数为 $a_x b_y$。两者绝对值均至多 $2K d(n)$，其中 $d(n)$ 为因数个数。用
$$
 \sum_{n\le t}d(n)^2\le t(1+\log t)^3
$$
即得 $\sum|a_x|^2\le 100 K^5 L,\ \sum |b_y|^2\le100 K^5 M$。该因数界由把两个除数写成 $gu,gv$ 且 $(u,v)=1$，再对 $t/(guv)$ 求和得到。

先在 $x$ 上用 Cauchy 不等式，再展开 $y,y'$ 的平方。对角线的内和至多 $2L$，非对角线上相位为 $Z(1/y-1/y')/x$，可用 (2)，因为
$$
 \frac{|Z|}{4M^2 L}\ge\frac{k}{2400\sqrt{6k}}\ge k^{0.3},
 \qquad
 \frac{|Z|}{ML}\le k^{B+2}.
$$
双重乘积区间条件在 $x$ 上仍是一个区间。因此每块的平方至多
$$
  (100K^5L)(100K^5M)(2L+2ML k^{-4\delta})
             \le 4\cdot10^4 K^{10}(LM)^2 k^{-4\delta} .
$$
至多 $16K^2$ 个块，用 (1) 即足够。最后去掉 $p^a,\ a\ge2$ 的贡献至多 $10K^2\sqrt{6k}$，因为每个指数至多有 $\sqrt{6k}$ 项，且 $a\le 3K$。得到 (3)。

## 3. 找出只在前一段出现的素数

有
$$
       \sum_{3k<p\le6k}\log p\ge k . \tag{4}
$$
为核对数值，写 $\vartheta(t)=\sum_{p\le t}\log p$。用 $\binom{2h}h$ 包含全部 $h<p\le2h$ 的素数，递推 $\vartheta(n)\le\vartheta(\lceil n/2\rceil)+2\lceil n/2\rceil\log2$，得 $\vartheta(2k)\le4k\log2+10K$。而
$$
 \log\binom{6k}{3k}\ge6k\log2-\log(6k+1).
$$
$2k<p\le3k$ 对此二项式没有贡献，每个素数的每一级幂至多贡献一次 $\log p$，所以减掉 $\vartheta(2k)$ 和至多 $10K^2\sqrt{6k}$ 的高次幂即得 (4)。

反设 $n\le k^B$。已核验的[三次下界与中心估计](README.md)给出 $n+1>k^3/32$，同时 $\log 4/k\le 4^{1/k}-1\le 2/k$，由各因子最大最小值夹住几何平均数可知
$$
                    (n+1)/k<m-n<3n/k.
$$
于是对 $|a|,|b|\le2^{22}$、不全零的整数 $a,b$，$Z=an+bm$ 落在 (3) 的绝对值范围中。若 $a+b=0$ 用间距下界，否则 $|Z|\ge n-2^{22}\cdot3n/k$。

取 1 周期三角形函数 $\phi(t)=\max(0,1-32\|t\|)$，$\|t\|$ 是到最近整数的距离。其 Fourier 系数为 $\widehat\phi(0)=1/32$ 和 $\widehat\phi(j)=32(\sin(\pi j/32)/(\pi j))^2$，全部非负且和为 1。取
$$
                  \phi(x-15/16)\phi(y-7/16).
$$
双重级数中任一频率超过 $2^{22}$ 的项的绝对值和至多 $128/(\pi^2\,2^{22})<10^{-5}$。在 $(x,y)=(n/p,m/p)$ 处代入，按 $\log p$ 加权求和。由 (3)、(4)，结果至少为
$$
 (1/1024-10^{-5})\sum_{3k<p\le6k}\log p-10^{-6}k>0 .
$$
故存在素数使 $\{n/p\}>29/32$ 而 $\{m/p\}<15/32$。此时 $n$ 后的第一个倍数距它小于 $3p/32<k$，$m$ 后的第一个倍数距它超过 $17p/32>k$。这与 $P_k(m)=4P_k(n)$ 矛盾。
