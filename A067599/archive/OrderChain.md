# 任意整除链上，长周期的总覆盖比例趋于零

这次允许同一个周期反复出现，允许周期包含任意多种素因子。要求不同周期可以排列成一条整除链。例如 $2^a3^b$ 的两个指数都可以变化，只要在同一顺序下不下降。

用[两族候选数](Phase.md)的记号
$$
 Q_t=(A\,10^{D+ht}+1)/B,\qquad t\ge0 .
$$
若一个素数 $p$ 整除过其中某一项，就称它的出现周期为 $m_p=\operatorname{ord}_{Bp}(10^h)$。它在下标中占的比例恰是 $1/m_p$。对任意整除链 $\mathcal C$ 和任意 $K\ge3$，有
$$
 \boxed{\quad\sum_{\substack{p\text{ 有命中}\\m_p\in\mathcal C,\ m_p\ge K}}
                \frac1{m_p}\ \ll\ \frac1{\sqrt{\log K}}.\quad} \tag{1}
$$
常数只依赖这两族的固定参数，和链的起点、相邻项倍数、项数无关。这是纸面证明。推导使用对数线性形式的下界，不依赖因子枚举。没有优化数值常数。

因此任意有限张这类素因子表所排除的下标比例，至多是右边的量。若有 $w$ 条链，右边可乘 $w$。例如在一条链中，周期为 $2^k$、$6^k$ 或 $k!$ 的全部大周期素因子，即使允许任意长的有限表，总覆盖比例仍可任意小。这里的结论限于有限表对应的自然密度上界，或左边收敛的倒数和。不能将其直接解释为无穷多个同余类的并在自然数中的上密度上界。

[素数幂周期的定理](Phase.md)没有周期下限，允许不同素数的幂放在一起，因子本身也允许是合数。这里 (1) 的特长是给出比例，并覆盖远比素数幂更一般的整除链。

## 1. 从候选数剥离出两个固定底数

记 $a=10^h,\ b=A\,10^D$。它们是乘法独立的正整数，因为 37 整除 $b$，不整除 $a$。对有命中的 $p$ 先忽略 $p\mid B$ 的有限情形。由 $a\equiv1\bmod B$ 和 $(p,B)=1$，
$$
 m_p=\operatorname{ord}_p(a),\qquad b\,a^t\equiv-1\pmod p .
$$
为保留精确周期，以下使用 $a$ 和 $b^2$ 两个底数。它们依然乘法独立，且
$$
 \operatorname{lcm}(\operatorname{ord}_p(a),\operatorname{ord}_p(b^2))=m_p .
$$

下面独立证明一个关于任意两个乘法独立的整数 $x,y>1$ 的估计。对 $p\nmid xy$，令 $o_p$ 为 $x,y$ 在模 $p$ 下两个阶的最小公倍数。置
$$
 G_n=\prod_{p:\,o_p=n} p^{\min(v_p(x^n-1),v_p(y^n-1))},\qquad
 z_n=\frac{\log G_n}{n}.
$$
不同 $G_n$ 两两互素。显然 $0\le z_n\le\min(\log x,\log y)$。

## 2. 同一个大整数的一批倍数

**引理。** 有仅依赖 $x,y$ 的有效常数 $\eta>0,C>0$，对每个正整数 $M$ 有
$$
 \boxed{\quad\sum_{1\le r\le M^\eta} z_{Mr}^2\le C .\quad} \tag{2}
$$

证明的关键是取同一个辅助多项式来控制全部 $r$，并让 $M$ 足够大，从而可以确认它在 $(x^M,y^M)$ 的取值非零。

[对数线性形式的 Baker–Wüstholz 界，见 Beukers 讲义定理 5.2.3](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2)给出一个有效的 $c\ge1$。对 $d\ge2$，只要 $(u,v)\ne(0,0)$ 且 $|u|,|v|\le d$，就有
$$
 |u\log x+v\log y|\ge d^{-c}.
$$
增大 $c$ 可包括一个系数为零的情形。固定 $\eta=1/(10(c+4))$。只需讨论充分大的 $M$。写 $R=\lfloor M^\eta\rfloor$。

对 $1\le r\le R$，暂取任意整数 $0\le h_r\le R^2$，并假定至少有一个非零。取
$$
 d=\max\left(2,\left\lceil\sqrt{\sum_{r\le R}r^2 h_r^2}\right\rceil\right)\ll R^{7/2}.
$$
求一个非零整数多项式
$$
 F(X,Y)=\sum_{0\le i,j\le d} c_{ij}X^iY^j
$$
使得对每个 $r$，它都属于理想
$$
 (X^r-1,Y^r-1)^{h_r}\ \subseteq\ \mathbb Z[X,Y]. \tag{3}
$$
写 $i=\alpha+ru,\ j=\beta+rv$，其中 $0\le\alpha,\beta<r$，把单项式展开为
$$
 X^\alpha Y^\beta(1+(X^r-1))^u(1+(Y^r-1))^v .
$$
对每个余数对 $\alpha,\beta$，令 $(X^r-1)^s(Y^r-1)^t$ 在 $s+t<h_r$ 时的系数为零。这样得到至多 $r^2 h_r(h_r+1)/2\le r^2h_r^2$ 个整数线性条件，每个矩阵元的绝对值不超过 $4^d$。总行数不超过 $d^2$，小于未知数个数。取一个极大非零子式和一个额外列，用余子式给出非零解。由行列式逐项估计，
$$
 \max_{i,j}|c_{ij}|\le (d^2)!\,4^{d^3}=\exp(O(d^3)).
$$

取非零项中 $i\log x+j\log y$ 最大的一项。它是唯一的。所有其他项在 $(x^M,y^M)$ 处的绝对值之和，除以该项的绝对值，至多
$$
 (d+1)^2\exp\big(O(d^3)-M d^{-c}\big)=o(1),
$$
因为 $d^{c+3}=o(M)$。所以 $F(x^M,y^M)\ne0$，并且其绝对值的对数为 $O_{x,y}(Md)$。

由 (3)，每个 $G_{Mr}^{h_r}$ 都整除这个整数。因各个 $G_{Mr}$ 两两互素，其乘积也整除该数。因此
$$
 \sum_{r\le R} r h_r z_{Mr}\le C_1\left(\sum_{r\le R} r^2 h_r^2\right)^{1/2} . \tag{4}
$$
其中 $C_1$ 与选择的 $h_r$ 无关，全部 $h_r=0$ 时也成立。

为得到 (2)，取 $J=1+\max(\log x,\log y)$，令
$$
 h_r=\left\lfloor R^2 z_{Mr}/(Jr)\right\rfloor,\qquad
 w_r=Jr h_r/R^2 .
$$
有 $0\le w_r\le z_{Mr}$ 且 $z_{Mr}-w_r\le Jr/R^2$。由 (4) 得
$$
 \sum w_r^2\le\sum w_r z_{Mr}\le C_1\left(\sum w_r^2\right)^{1/2}.
$$
所以 $\sum z_{Mr}^2\le2 C_1^2+2J^2\sum r^2/R^4=O_{x,y}(1)$，引理得证。

## 3. 从倍数到任意整除链

令 $T\ge\log 3$。先看
$$
 n\in\mathcal C,\qquad T\le\log n<(1+\eta)T .
$$
若不空，取其中最小者 $M$。所有其他数都是 $M$ 的倍数，且 $n/M\le e^{\eta T}\le M^\eta$。由 (2)，此段 $\sum z_n^2\le C$。这段中不同 $n$ 的个数为 $O(T)$，因为后一个数至少是前一个的两倍。由柯西不等式
$$
 \sum \frac{z_n}{\log n}\ll T^{-1/2}.
$$
取 $T=(1+\eta)^j\log K$，对 $j\ge0$ 求几何级数便得
$$
 \sum_{\substack{n\in\mathcal C\\n\ge K}}\frac{z_n}{\log n}
 \ll_{x,y}(\log K)^{-1/2}. \tag{5}
$$

回到第 1 节，取 $x=a,\ y=b^2$。每个 $p\nmid B$ 若周期为 $n$，则 $p\mid G_n$ 且 $n\mid p-1$，故 $p>n$。这些素数的个数不超过 $\log G_n/\log n$。用 (5) 即得 (1)，有限个 $p\mid B$ 增大常数后也可包含。

## 4. 对完整最大公因数也成立的估计

不要求每个素因子有精确的阶。对任意整除链 $\mathcal C$，置
$$
 b_n=\frac{\log\gcd(x^n-1,y^n-1)}n .
$$
则有
$$
 \sum_{\substack{n\in\mathcal C\\T\le\log n<(1+\eta)T}} b_n^2
       \ll_{x,y}1,\qquad
 \sum_{\substack{n\in\mathcal C\\ n\ge K}}\frac{b_n}{\log n}
       \ll_{x,y}(\log K)^{-1/2}. \tag{6}
$$
仍取第 3 节的 $M$，令 $X_0=x^M,Y_0=y^M$。对每个 $d\le R$ 令 $H_d$ 为用底数 $X_0,Y_0$ 代替 $x,y$ 时，$G_d$ 中的奇数部分。以 $H_d$ 代替 $G_{Md}$，第 2 节取值和整除的论证逐字适用，因为 $H_d$ 互素，且 $H_d\mid\gcd(x^{Md}-1,y^{Md}-1)$。特别注意，对数间隔仍然用原来固定的 $x,y$。可得
$$
 a_d=\frac{\log H_d}{Md},\qquad \sum_{d\le R}a_d^2\ll_{x,y}1.
$$
若奇素数 $p\mid H_d$ 且 $d\mid r$，则它在完整最大公因数中的指数比在 $H_d$ 中多 $v_p(r/d)$。这是因为 $p\mid Z-1$ 时，把指数乘以 $p$，$Z^p-1$ 中的指数增加一，把指数乘以与 $p$ 互素的数则不变。这两条由二项展开和等比求和分别得到。全部额外贡献不超过 $\log r$。对 2，若 $x$ 为偶数就没有贡献，若为奇数，由反复平方和 $x^{2j}\equiv1\bmod8$ 可知 $v_2(x^{Mr}-1)\le v_2(x^2-1)+v_2(Mr)$。于是
$$
 b_{Mr}\le \sum_{d\mid r}(d/r)a_d + O_{x,y}\left(\frac{\log(2Mr)}{Mr}\right).
$$
误差的平方和有界。主项也有界。事实上，对链上的 $r$ 取行向量 $u_r=((d/r)\mathbf 1_{d\mid r})_{1\le d\le R}$。若 $r\mid s$，则
$$
 \langle u_r,u_s\rangle=\frac rs\sum_{j\mid r}j^{-2}\le2r/s .
$$
因链上的相邻倍数至少是 2，内积矩阵每行的和不超过 6。因此对任意实数 $c_r$，由 $2|c_r c_s|\le c_r^2+c_s^2$ 得
$\|\sum c_r u_r\|^2\le6\sum c_r^2$。取 $c_r=\langle a,u_r\rangle$，再用柯西不等式得 $\sum c_r^2\le6\|a\|^2$。这证明了 (6) 第一式，第二式用第 3 节的同一求和方法得到。
