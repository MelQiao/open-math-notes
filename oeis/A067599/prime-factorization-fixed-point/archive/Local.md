# 任意前缀下，末两项的长度差受到什么限制

令 $M\ge2,\ A=a(M)$，$n=M r q$，素数 $r<q$ 均大于 $M$ 的全部素因数。记两者的位数为 $k,t$。假定 $n$ 是不动点。取正整数 $D$，记
$$
 H=M+100,\qquad h=t+1-D(k+1).
$$
若 $cr=a_0 10^k+b$，其中 $a_0,c$ 为正整数，$b$ 为整数，令 $L=\max(a_0,|b|,c)$。下表中**任何一条成立**，就有
$$
 \boxed{10^k < 11\cdot10^{|t-Dk|}((M+10)L)^{D+1}.} \tag{1}
$$

| 条件 | 适用范围 |
|---|---|
| $M$ 为素数幂 | 任意 $D$ |
| $h\le0$ | 奇数 $D$ |
| $h>0,\ 10\nmid A,\ D+1\nmid h$ | 任意 $D$ |
| $A\bmod5\in\{2,3\}$ | 奇数 $D$ |
| $5\nmid A,\ A\bmod5\ne4$ | $D\equiv3\bmod4$ |
| $h>0,\ A$ 为奇数，$2^{\min(3,\lfloor h/(D+1)\rfloor)}\nmid A+1$ | 奇数 $D$ |

这些条件均有 Lean 证明。它们保证下面的有理根检验通不过。表中没有列到的情形也可能通不过。例如 $M$ 恰有两个素因数且较大的重复时，另有[外部整数计算](DoubleAffine.md)。在 $D=1$ 时，若 $M=Bp$，$B\ge2$ 且 $p\ge B^{20}$ 是素数，则也能排除有理根，见[二次方程的分解](SplitDigits.md)。

若 $r$ 是开头、一段非空数字重复若干次、结尾的拼接，记只保留一份重复块的总位数为 $\ell$。由[重复块的等比求和](Affine.md)可取 $L\le10^\ell$，于是
$$
 k\le |t-Dk|+(D+1)(\ell+\ell_{10}(M+10))+1 .
$$
这里 $\ell_{10}(x)$ 表示整数 $x$ 的十进制位数。例如 $A$ 模 5 余 2 或 3 时，若 $t/k$ 趋近一个奇数 $D$ 且 $M$ 固定，则 $\ell\ge(1/(D+1)-o(1))k$。

在 $D=1$ 时，[最后两个位数之差的有效限制](MovingPrefix.md#5-单段重复时的-lean-定理)给出另一个适用于所有前缀的判据，使用原题定义。允许任意固定段数时，还可使用[同一页的纸面证明](MovingPrefix.md)。

## 1. 有理根及其在 2、5 处的限制

[末两项恒等式](Progression.md)及编码给出
$$
 (M,10)=1,\qquad 21\le A,\qquad 100A+100<M\le10000A+1110.
$$
用 $X=10^{k+1}$ 对应的尺度，所需检验的多项式是
$$
 F(X)=M+10^h X^D(MA X+H). \tag{2}
$$
与 [Affine.md](Affine.md) 中的多项式相比，自变量缩放了 10 倍。各系数为正，故实根只能为 $-w/u$，其中 $u,w>0$。当 $D$ 为奇数时，必须有 $MAw<Hu$，特别地 $2w<u$。若 $h\le0$，则 $10^h H(w/u)^D<M$，不可能抵消常数项。

现设 $h>0$ 且 $u,w$ 为正整数。代入、清分母，得
$$
 10^h M A w^{D+1}=10^h H w^D u+(-1)^D M u^{D+1}. \tag{3}
$$
任取 $p=2$ 或 $5$，要求 $p\nmid A$。写 $l=v_p(u),\ t_0=v_p(w)$。三项的赋值依次为
$$
 h+(D+1)t_0,\quad h+D t_0+l,\quad (D+1)l.
$$
最小值至少出现两次。若 $l\le t_0$，只有第三项最小，矛盾。故 $l>t_0$，第一项与第三项赋值相同，于是 $h=(D+1)z$，$z=l-t_0\ge1$。写 $u=p^l x,\ 10^z w=p^l y$，则 $x,y$ 都不被 $p$ 整除。式 (3) 化成
$$
 M A y^{D+1}=10^z H y^D x+(-1)^D M x^{D+1}.
$$
当 $D$ 为奇数时，得到 $p^z\mid A y^{D+1}+x^{D+1}$。

* 模 5 的非零平方只有 1 和 4，非零四次幂只有 1。因此 $p=5$ 时 $A$ 模 5 只能为 1 或 4，若 $4\mid D+1$ 则只能为 4。
* 奇数的平方模 8 为 1。因此 $p=2$ 时 $2^{\min(3,z)}\mid A+1$。

如果 $10\nmid A$，就至少有一个素数能用于上述赋值计算。素数幂前缀的无根结论另见 [Affine.md](Affine.md)。

## 2. 为什么估计里可以约去一个 $M$

记 $R=10^k,\ Q=10^t,\ B=Mr-10$，取 $i,j\ge0$ 使 $i-j=t-Dk$ 且 $\min(i,j)=0$。令 $U=M a_0,\ V=10c-Mb$。与 [Affine.md 第 2 节](Affine.md) 相同，有
$$
 B\mid E,\qquad E=10^j M U^{D+1}+10^{i+1}V^D(10 M A V+H U).
$$
这里 $E=10^j U^{D+1} F(10V/U)$，所以无根条件给出 $E\ne0$。

再看两项，$M\mid U$，故 $M\mid E$。由 $(M,10)=1$ 有 $(M,B)=1$。因此 $M B\le |E|$。另一方面 $M R\le11 B$，且
$$
 |E|\le10^{\max(i,j)} ((M+10)L)^{D+1}(M+100 M A+10H).
$$
由 $100A+100<M$ 和 $M\ge110$，括号 $M+100 M A+10H<M^2$。合并这三个不等式并约去 $M^2$，便得到 (1)。

## 3. 千位数的具体结论

若 $M=p^u$，已有 $M<10^{10}$。当 $t=k$，取 $D=1$ 得
$$
 10^k<11 (M+10)^2\,10^{2\ell}<10^{22+2\ell}.
$$
所以 $k\le 2\ell+21$。若两个素数都是 1,000 位，必须有 $\ell\ge490$。这只限制一段可压缩的重复块，没有断言这样的素数或解存在。

## 4. 对应的 Lean 定理

下列定理都在 `DecimalFixedPoint.Affine` 内。

* [LocalRay.lean](LocalRay.lean) 的 `rescale` 证明式 (3) 的赋值结论。[LocalObstruction.lean](LocalObstruction.lean) 的 `possible_of_rescaled` 处理各个模数。
* [LocalEval.lean](LocalEval.lean) 的 `pass_of_zero` 证明若 $E=0$，则长度参数必通过 `Pass`。其中用 $i+1\le j+D$ 表示 $h\le0$。
* [SharperHeight.lean](SharperHeight.lean) 的 `sharper` 证明式 (1) 所需的整除和大小估计。[LocalHeight.lean](LocalHeight.lean) 的 `digit_bound`、`word_bound` 直接使用 `OeisA67599.a`。Lean 允许任意表示 $i-j=t-Dk$ 的非负数对，并在结论中使用 $\max(i,j)$。
* [SharperWords.lean](SharperWords.lean) 的 `last_two_word` 直接处理 $A\bmod5\in\{2,3\}$。[LocalChecked.lean](LocalChecked.lean) 的 `equal_word` 和 `thousand` 不需要额外假设表格计算已经完成。

