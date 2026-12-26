# 两族中能出现的素数占多少

[两素数情形](Phase.md)给出
$$
 Q_t=(A10^{D+Ht}+1)/B,\qquad t=0,1,\ldots
$$

| $A$ | $D$ | $H$ | $B$ |
|---:|---:|---:|---:|
| 37 | 667 | 930 | 2177 |
| 74 | 137 | 199 | 2391 |

令 $\mathcal P_A$ 为至少整除过一项 $Q_t$ 的素数集合。记
$$
 S=\prod_{p\ \mathrm{prime}}\left(1-\frac{p}{p^3-1}\right),\qquad
 \delta_{37}=\frac{3485660104993}{9700261495400}S,\qquad
 \delta_{74}=\frac{3779225681010603}{3797208084065200}S.
$$
对这两组参数分别有
$$
 \boxed{\quad
 \limsup_{x\to\infty}\frac{\#\{p\in\mathcal P_A:p\le x\}}{\pi(x)}
 \le\delta_A,\qquad
 \limsup_{x\to\infty}\frac1x\sum_{\substack{p\le x\\p\in\mathcal P_A}}\log p
 \le\delta_A .\quad} \tag{1}
$$
其中 $0.20696356<\delta_{37}<0.20696357$，$0.57323240<\delta_{74}<0.57323241$。分母是**所有素数**的个数。这个上界没有估计某一项为素数的概率。

这是 [Moree 与 Stevenhagen 的两变量 Artin 问题](https://arxiv.org/pdf/math/9912250#page=2)在两组具体参数上的计算。他们的定理 2 在广义黎曼假设下给出密度。这里仅用上界，先对固定的有限扩张用 Chebotarev 密度定理，最后取极限，所以 (1) 不需要广义黎曼假设，也不需要 abc。因 $H>1$，不宜直接套用论文中定理 3 的通用系数。以下给出推导，特别处理两个负数的平方类。

## 1. 有限层的上界

令 $a=10^H,\ b=-A10^D$。除去整除 $10AB$ 的有限个素数，$p$ 在表中出现当且仅当 $b\bmod p$ 属于由 $a$ 生成的乘法子群。确实，$ba^t\equiv1\bmod p$ 就是分子整除条件。若 $b$ 在子群内，总能取非负的 $t$ 使等式成立。

令 $I_p(c)=(p-1)/\operatorname{ord}_p(c)$。因乘法群是循环群，条件等价于 $I_p(a)\mid I_p(b)$。固定任意正整数 $M$，只要求 $(I_p(a),M)\mid I_p(b)$，则其指示函数为
$$
 \sum_{ij\mid M}\mu(j)\,\mathbf1_{ij\mid I_p(a),\ i\mid I_p(b)} . \tag{2}
$$
对固定 $i\mid (I_p(a),M)$，内层莫比乌斯求和只在 $i=(I_p(a),M)$ 时为 1，其余情形均为 0。

写 $n=ij$，令 $K_n=\mathbb Q(\zeta_n)$。除了有限个素数，(2) 中的两个整除条件等价于 $p$ 在
$$
 F_{i,j}=K_n(a^{1/n},b^{1/i})
$$
中完全分裂。先要求 $p\equiv1\bmod n$，再要求 $a,b$ 分别为模 $p$ 的 $n$ 次幂、$i$ 次幂，便得上述等价。故 (2) 的密度等于 $\sum_{ij\mid M}\mu(j)/[F_{i,j}:\mathbb Q]$。这个结论对计数和以 $\log p$ 加权的计数都成立。任意 $M$ 都给出上界。

## 2. 算出域的次数

写 $k=n/(n,H)$，则 $K_n(a^{1/n})=K_n(10^{1/k})$。由 [Kummer 理论的次数公式及分圆域中的二次子域判别](https://arxiv.org/pdf/math/9912250#page=4)，有
$$
 [F_{i,j}:\mathbb Q]=\varphi(n)ki/E_{i,j}.
$$
其中 $E_{i,j}$ 是 $0\le r<k,\ 0\le s<i$ 内满足
$$
 10^{r/k}(b^{1/i})^s\in K_n
$$
的数对个数。为验证这一点，扩张的 Galois 群把所添两个根分别乘以 $k$ 次和 $i$ 次单位根。上述数对恰为该子群的零化子，故其大小乘扩张次数为 $ki$。

若有这样的数对，取绝对值 $w=10^{r/k}|b|^{s/i}$。去掉负号产生的单位根后，$w$ 属于 $K_{2n}$，从而 $\mathbb Q(w)$ 是全实的。又 $w^n\in\mathbb Q$，所以每个共轭只能是 $\pm w$，得 $w^2\in\mathbb Q$。因 $v_{37}(|b|)=1$，先有 $2s/i$ 为整数，再对素数 5 取赋值，得 $2r/k$ 为整数。因此只有 $0$ 和半周两种可能。

令 $\Delta_{ef}$ 为 $\mathbb Q(\sqrt{10^e b^f})$ 的判别式绝对值，$\Delta_{00}=1$。取 $e=2r/k,\ f=2s/i$，则
$$
 E_{i,j}=\sum_{e,f\in\{0,1\}}
 \mathbf1_{2^e\mid k,\ 2^f\mid i,\ \Delta_{ef}\mid n} .
$$
这里 $b$ 的负号必须恢复。具体数值如下。

| $A$ | $\Delta_{10}$ | $\Delta_{01}$ | $\Delta_{11}$ |
|---:|---:|---:|---:|
| 37 | 40 | 1480 | 148 |
| 74 | 40 | 740 | 296 |

$H=930=2\cdot3\cdot5\cdot31$ 和 $H=199$ 都没有平方因子。只要 $(e,f)\ne(0,0)$ 且 $\Delta_{ef}\mid n$，就有 $4\mid n$，故 $2\mid k$。仅需考虑 $j$ 无平方因子，故也有 $2\mid i$。所以两个额外的奇偶条件自动成立。

## 3. 求和

按 $n=ij$ 合并有限和，利用 $\sum_{j\mid n}j\mu(j)=\prod_{p\mid n}(1-p)$，得到
$$
 \sum_{e,f\in\{0,1\}}\ \sum_{\Delta_{ef}\mid n,\ n\mid M}
 \frac{(n,H)}{n^2\varphi(n)}\prod_{p\mid n}(1-p).
$$
每种 $(e,f)$ 对应同一个乘性函数，只是整除限制不同。写 $y_p=p^{1+\mathbf1_{p\mid H}}$，则在 $p^r,\ r\ge1$ 处该函数等于 $-y_p/p^{3r}$。由绝对收敛，可令 $M$ 沿阶乘趋于无穷。没有限制的欧拉积为
$$
 B_H=\prod_p\left(1-\frac{y_p}{p^3-1}\right)
 = S\prod_{p\mid H}\frac{p^3-1-p^2}{p^3-1-p}.
$$
要求 $v_p(n)\ge s\ge1$ 时，把整个局部因子换成从 $s$ 开始的尾和，故相对于 $B_H$ 的乘数为
$$
 R(p,s)=\frac{-y_p}{p^{3(s-1)}(p^3-1-y_p)}.
$$
于是 (1) 的两个上界都可以取
$$
 B_H\left(1+\sum_{(e,f)\ne(0,0)}
                    \prod_{p^s\parallel\Delta_{ef}}R(p,s)\right).
$$
代入上表得到开头两个有理系数。这里是对一系列上界取极限，不必交换素数计数和无穷求和的次序。

## 4. 复核

运行 `python3 HitDensity.py`。[复核脚本](HitDensity.py) 对 $M=2^j\cdot3^2\cdot5\cdot31\cdot37\cdot199$，$j=1,2,3,6$，比较直接计算有限层的 (2) 和按素数拆开的有限和。前一种方法先添 10 的根，再检查 $b$ 的平方根是否已包含在先前的域中。脚本还用有理数计算最终系数和常数区间。利用
$$
 S=\frac{6}{\pi^2}
 \prod_p\left(1-\frac1{(p^2-1)(p^3-1)}\right),
$$
在 $p\le N=300$ 截止时，尾积介于 $1-N^{-4}$ 和 1 之间，因为缺项和小于 $\sum_{n>N}4/n^5$。数值校验用到 $3.141592653589793<\pi<3.141592653589794$ 及 $\log 10>2.302585092994$。

[HitPowers.lean](HitPowers.lean) 证明一旦整除，所有命中指数恰占乘法阶的一个剩余类。密度估计为纸面证明，脚本只核对算术。如何用 (1) 限制单项中的大素因数，见[一次素因数的总量](LargePart.md)。
