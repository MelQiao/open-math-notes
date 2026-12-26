# 最大素数的位数可以任意大

[同位数定理](Balance.md)对同样长的尾部素数给出了很实用的界。若最大的素数长得多，下面的多项式方法依然有效。这里给出独立的证明，最后一节列出 Lean 定理及其与纸面推导的关系。

设 $m\ge2$，$A=a(m)$，$n=m r_1\cdots r_d q$，其中 $d\ge2$。素数 $r_1<\cdots<r_d<q$ 都比 $m$ 的每个素因数大。记 $r_i$ 有 $k_i$ 位，$k=k_1$，$q$ 有 $t$ 位。置
$$
 W_i=10^{k_i-k},\qquad W=\prod_i W_i,\qquad Z=10^{k+1}.
$$
假设 $A\ge2 W_2+2$。例如前两个尾部素数位数相同时，这一条件自动满足。对 $q$ 只要求它是最大的素数。

**定理。** 若 $a(n)=n$，并且
$$
 c_i r_i=a_i 10^{k_i}+b_i,\qquad
 1\le a_i,c_i\le H_i,\qquad |b_i|\le H_i,
$$
各描述参数均为整数，则取
$$
 B=\prod_i H_i,\qquad H=(m+A+12d+11)\,11^d B W,
$$
对所有正整数 $D$ 有
$$
 10^{k+1}\le (2H)^{D+2}\,10^{|t+1-D(k+1)|}. \tag{1}
$$
取最接近 $(t+1)/(k+1)$ 的整数，得到
$$
 (k+1)^2\le\big(2(t+1)+5(k+1)\big)\log_{10}(2H). \tag{2}
$$

特别地，固定 $m,d$ 和各个 $k_i-k$。若每个 $r_i$ 都由固定开头、一个重复次数可变的固定块和固定结尾拼成，则 $H$ 有界。假如有越来越大的这样的解，最大素数的位数必须至少按 $k^2$ 增长。若 $q$ 只有 $O(k)$ 位，所有 $r_i$ 保留一份重复块后的总长必为 $\Omega(k)$。

在本页假设下，固定模板还有更强的[超平方结论](AllTemplates.md)，即 $t/k^2\to\infty$。它使用了子空间定理的一个推论，尚未形式化。

当 $D=1$，可进一步去掉 $A$ 的下界，见[连续的单次素因数](LinearTails.md)。其中 $d=2$ 已由 [CubicBound.lean](CubicBound.lean) 的 `cubic` 和 [CubicWords.lean](CubicWords.lean) 的 `cubic_words` 在 Lean 中证明。这一步对 $d\ne3$ 无条件成立。$d=3$ 时，结合外部整数计算，对单次素因数总共不超过 80 个的情形也成立。

当 $A<2W_2+2$ 且 $D$ 可以任意变化时，也有一个[只限制第一个分母的有限性定理](TailDenominators.md)。另外，[末素数与中间素数个数的关系](TailSlope.md)给出不依赖前缀和位数差的结论。若 $D\ge2$ 且 $d\ge10^{14}(D+1)^{10/3}$，式 (1) 对任意 $A$ 成立。若 $D\nmid t+1$，只需 $d>9D+25$。

## 1. 为什么不会出现一个整除恒等式

若某个 $H_i\ge 10^{k_i}$，(1) 已成立。否则 $a_i\le c_i$，因为 $(a_i-c_i)10^{k_i}<-b_i$。令
$$
 u_i=a_i/c_i,\quad \alpha_i=u_i W_i/10,\quad \beta_i=b_i/c_i,\qquad
 R_i(X)=\alpha_i X+\beta_i .
$$
有 $0<u_i\le1$，$R_i(Z)=r_i$。将分解乘积和原题的编码分别写成两个多项式
$$
 P(X)=m\prod_i R_i(X)-10,\qquad
 T(X)=A W X^d+\sum_{i=1}^d (10R_i(X)+1)
            \left(\prod_{j>i} W_j\right) X^{d-i}.
$$
不动点条件恰好给出
$$
 P(Z)q=10^{t+1}T(Z)+1. \tag{3}
$$

**关键引理。** 对每个实数 $c>0$ 与正整数 $D$，$P$ 都不整除 $1+c X^D T(X)$，即使允许实系数商也不行。

假设有这样的商 $Q$，写作 $\sum_{j=0}^D q_j X^j$，负下标系数视为 0。

### 1.1 实根先限制全部截距

若任一 $\beta_i\le0$，取所有 $R_i$ 的根中最大的一个 $x_0\ge0$。此时 $P(x_0)=-10$，且 $P(X)$ 趋向正无穷。所以它在 $x_0$ 右侧有一个实根 $x$。那里所有 $R_i(x)>0$，故 $1+cx^D T(x)>0$，矛盾。由此每个 $\beta_i>0$。同理若 $P(0)<0$ 也有正实根，若 $P(0)=0$ 则常数项矛盾。故 $P(0)>0$。

### 1.2 从最高次的三项往下比较

定义
$$
 \rho_i=\beta_i/\alpha_i>0,\quad S=\sum_i\rho_i,\quad
 E=\sum_{i<j}\rho_i\rho_j-\frac{10}{m\prod_i\alpha_i}\,\mathbf 1_{d=2},
 \qquad r=\min(\rho_1,\rho_2).
$$
则 $P$ 的前三项系数除以首项系数后是 $1,S,E$。$T$ 的前三项系数除以 $W$ 后是
$$
 L=A+u_1,\qquad B_1=1+u_1\rho_1+u_2,\qquad
 B_2=(1+u_2 W_2\rho_2+u_3)/W_2,
$$
其中 $d=2$ 时取 $u_3=0$。写 $b=B_1/L,\ e=B_2/L$。因 $D+d-2\ge1$，右边的常数 1 不影响三项比较，故
$$
 q_D>0,\quad q_{D-1}/q_D=b-S,\qquad
 q_{D-2}/q_D=S^2-E-b S+e .
$$

对于 $v=0$ 或 $v=r$，置 $x=S-v$。有 $x\ge\rho_1$，并且
$$
 S^2-E-vS\ge\frac12(S-v)^2,
$$
因为 $\sum \rho_i^2\ge v^2$。结合 $B_1\le2+x,\ B_2\ge1/W_2$，得
$$
 \frac{L}{q_D}(q_{D-2}+v q_{D-1})
 \ge (L/2-1)x^2-2x+1/W_2>0.
$$
最后一个二次式恒正，因为 $L>2W_2+2$。所以
$$
 q_{D-2}>0,\qquad q_{D-2}+r q_{D-1}>0. \tag{4}
$$
$D=1$ 时第一条已经矛盾。

### 1.3 从常数项往上比较

以下 $D\ge2$。由 $P Q=1+c X^D T$ 可知 $Q(-Y)$ 的 0 至 $D-1$ 次项与 $1/P(-Y)$ 相同。写 $C=m\prod_i\beta_i>10$，则在 $Y=0$ 附近
$$
 \frac1{P(-Y)}
 =\frac1C\sum_{h\ge0}(10/C)^h
     \prod_{i=1}^d(1-Y/\rho_i)^{-(h+1)}.
$$
右边在 0 的某个复邻域内正规收敛。确实，取足够小的 $\varepsilon>0$，使 $C\prod_i(1-\varepsilon/\rho_i)>10$ 且 $\varepsilon<\min\rho_i$，在闭圆盘 $|Y|\le\varepsilon$ 上用几何级数比较即可。

因此所有系数 $d_j=[Y^j](1/P(-Y))$ 严格为正。再将右边乘以 $1-Y/r$，每一项都少了一个 $(1-Y/r)^{-1}$，余下乘积仍有非负系数。于是 $r d_{j+1}\ge d_j$。

有 $q_{D-2}=(-1)^{D-2}d_{D-2}>0$，故 $D$ 为偶数。于是
$$
 q_{D-2}+r q_{D-1}=d_{D-2}-r d_{D-1}\le0,
$$
与 (4) 矛盾。这就证明了引理。

也可只用形式幂级数。在 $\prod_i(1-Y/\rho_i)^{-1}=U(Y)$ 中，$U(0)=1$，于是
$$
 \frac1{P(-Y)}=\frac{U}{C-10}\sum_{j\ge0}
       \left(\frac{10(U-1)}{C-10}\right)^j.
$$
每一阶系数只需有限项，并且 $(1-Y/r)U$ 的系数都非负，直接得到同一组不等式。

## 2. 从整数点回到多项式

令 $C_0=10^d\prod_i c_i$，$P_0=C_0 P,\ T_0=C_0 T$。这是两个整系数多项式。令 $\|f\|$ 表示系数绝对值之和，则
$$
 \|P_0\|\le(m+10)11^d W B,\qquad
 \|T_0\|\le (A+12d)10^d W B.
$$
前者把每个线性因子化为 $a_i W_i X+10b_i$。后者对 $10R_i+1$ 用分子绝对值之和不超过 $(W_i+11)H_i$。

令 $h=t+1-D(k+1)$，$h_\pm=\max(\pm h,0)$，置
$$
 f=10^{h_+} X^D T_0+10^{h_-}C_0.
$$
由 (3) 有 $P_0(Z)\mid f(Z)$，且 $\|P_0\|\le H,\ \|f\|\le10^{|h|}H$。用整系数伪除法对 $f$ 除以 $P_0$。具体做法是每一步将当前多项式乘以 $P_0$ 的首项系数，再减去 $P_0$ 的一个单项式倍数以消去最高项。这使次数至少降 1，系数绝对值之和至多乘以 $2H$。至多 $D+1$ 步后得到 $\deg R<d$ 且
$$
 P_0(Z)\mid R(Z),\qquad \|R\|\le(2H)^{D+1}10^{|h|}H .
$$
第 1 节引理保证 $R$ 不是零多项式。

如果 (1) 不成立，则 $Z>2H$ 且 $Z>2\|R\|$。此时 $R(Z)\ne0$，否则最低次的非零整数系数会被 $Z$ 整除。又因 $P_0$ 首项系数是正整数，
$$
 0<|R(Z)|\le\|R\|Z^{d-1}<Z^d/2<P_0(Z),
$$
与整除矛盾。故 (1) 成立。再由 $|h|\le(k+1)/2$ 和 $D\le (t+1)/(k+1)+1/2$ 即得 (2)。


## 3. Lean 中的结论

所有定理位于 `DecimalFixedPoint.PolyTail`。起点是上游的 `OeisA67599.a`。`Ordered m (ps ++ [q])` 要求 $m\ge2$，这段按严格升序排列的素数都大于 $m$ 的所有素因数。

* [PolyBound.lean](PolyBound.lean) 的 `every_D` 是式 (1)。[PolyGrowth.lean](PolyGrowth.lean) 的 `quadratic` 把式 (2) 两边都乘以 $\log 10$，以自然对数书写。`discrete` 是纯整数版本，只要 $2H\le10^b$ 就可把 $\log_{10}(2H)$ 换成 $b$。
* [PolyWords.lean](PolyWords.lean) 的 `words_every_D` 直接以每个素数的开头、重复块、结尾为输入。设总保留位数为 $b$，$e=\sum_i(k_i-k)$，则式 (1) 可取 $H=(m+A+12d+11)11^d10^{b+e}$。`repeated_words` 由此给出
  $$
  (k+1)^2\le \big(2(t+1)+5(k+1)\big)\big(\ell(2(m+A+12d+11))+2d+b+e\big).
  $$
  每个素数的重复块和重复次数可以各不相同。

例如令 $m=3^{12}=531441,\ A=312$，接着两个 1,000 位素数，最后接一个 10,000 位素数。取 $D=10$，有 $|t+1-D(k+1)|=9$。式 (1) 给出
$$
10^{1001}\le (128692696\cdot 10^b)^{12}10^9 .
$$
若 $b\le74$，右边小于 $10^{995}$，所以必须保留至少 75 位。这是同一文件的 `one_thousand`，包括从原题到数值矛盾的全过程。这个例子没有要求最后那个素数具备重复结构，也没有断言存在这样一组解。

### 证明路径

[PolyData.lean](PolyData.lean) 的 `Block` 在 [BalanceData.lean](BalanceData.lean) 的有理式描述上加一项 $W_i$。先除去分母多项式的正首项系数，用 $\prod(X+\rho_i)-g$ 表示归一化分母，同时把 $T$ 除以 $W$。`Identity` 允许正的常数项和正的比例系数，所以清分母或归一化都适用。

1. [PolyRoot.lean](PolyRoot.lean) 用介值定理证明所有截距为正。[PolyHigh.lean](PolyHigh.lean) 反转系数次序，比较最高的三项。
2. [PolyLow.lean](PolyLow.lean) 避开了幂级数。它把商依次乘以 $X+\rho_i$，跟踪系数乘以交替符号后的正性。把指定的 $X+r$ 放在最靠近商的位置，就得到严格不等式 $d_j<r d_{j+1}$。[PolyConflict.lean](PolyConflict.lean) 合并两端的约束，[PolyCode.lean](PolyCode.lean) 的 `no_quotient` 对实际编码多项式排除整除恒等式。
3. [PolyCap.lean](PolyCap.lean) 的 `Cap` 由整数单项式、加法和上界放宽生成。逐项证明系数为整数，且在任意有限集合中系数绝对值之和不超过上界。[PolyDivide.lean](PolyDivide.lean) 的 `force` 证明在足够大的整数点上一旦有整除，便必须有多项式整除。[PolyScale.lean](PolyScale.lean) 将它与第 2 步合并。
4. [PolyDen.lean](PolyDen.lean) 和 [PolyNum.lean](PolyNum.lean) 证明清分母后的系数界。[PolyJoin.lean](PolyJoin.lean) 从素因数列表逐次追加素数，推出式 (3)，最后由 `hit` 得到伪除法所需的整数点关系。
