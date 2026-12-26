# 已知 $Bq-1$ 的分解，能否直接用来证明 $q$ 是素数

两条基本候选族都满足
$$
 Bq=A10^D+1,\quad
 (A,B,D)=(37,2177,667+930j)\ \text{或}\ (74,2391,137+199j),
 \qquad j\ge0 .
$$
若商 $q$ 是素数，就解决了原题。分解 $Bq-1$ 很容易，但常用的素性证明需要另外的阶信息。这里考察两种能否把已知分解转成大阶的方法。结论是这两种方法中由 **2 和 5** 提供的部分都很小。其他素因数、其他曲线和其他素性证明方法没有被排除。全文没有判定任何新商为合数或素数。

对非零整数 $x$ 记 $[x]_{10}=2^{v_2(x)}5^{v_5(x)}$。下文 $f$ 为任意正整数，无论多大。

## 1. 乘法群中的精确公式

对两族的任意整数商，无需先假设它是素数，
$$
 \begin{array}{c|c|c}
 A &[q^{4f}-1]_{10} &[q^f\pm1]_{10}\ \text{均整除}\\ \hline
 37&2560[f]_{10}&640 f\\
 74&160[f]_{10}&40 f
 \end{array}
$$
若 $q$ 是素数，$\mathbb F_{q^f}^\times$ 的阶是 $q^f-1$。即便允许扩大 $f$，这个阶中只含 2、5 的因子也至多线性增长。

事实上 $25600=2^{10}5^2\mid10^D$，求逆即得
$$
 \begin{array}{c|c|c}
 B&q\bmod25600&q^4-1\bmod25600\\\hline
 2177&10113&2560\\
 2391&4711&3040
 \end{array}
$$
所以 $q^4-1$ 在 2 和 5 处的赋值分别为 $(9,1)$ 与 $(5,1)$。用第 3 节的提升公式即得中列。最后一列用
$$
 q^{4f}-1=(q^f-1)(q^f+1)(q^{2f}+1)
$$
以及右边三个因子都是偶数。见 [DecimalOrder.lean](DecimalOrder.lean) 与 [DecimalFields.lean](DecimalFields.lean) 的 `family37`、`family74`、`neighbors`。

## 2. 由分子给出的四个二次型

若 $q$ 是素数，某条定义在 $\mathbb F_{q^f}$ 上的椭圆曲线的 Frobenius 为 $\pi$，则点数为 $q^f+1-\operatorname{Tr}(\pi)$。见 [Sutherland 讲义第 7 讲](https://math.mit.edu/classes/18.783/2023/LectureNotes7.pdf#page=1)。在虚二次表示下这就是 $N(\pi-1)$。这也是[复乘曲线素性证明框架](https://arxiv.org/pdf/1404.0107#page=6)所用的核。以下给出一个纯整数结论，适用于能作指定表示的情形，不要求先构造曲线。

令 $s$ 如表中所列，$\theta^2=-s$，$N(x+y\theta)=x^2+s y^2$。各行均有
$$
 \alpha=1+t\theta,\qquad N(\alpha)=Bq .
$$

| $A$ | $j$ | $s$ | $t$ | $t\bmod B$ | $h$ | $\beta$ | $(a,b)$ |
|---|---|---:|---|---:|---:|---|---|
|37|$2i$|370|$10^{333+930i}$|1973|2|$-1153+96\theta$|$(15,3)$|
|37|$2i+1$|370|$10^{798+930i}$|729|6|$8615139983-295143420\theta$|$(9,4)$|
|74|$2i$|185|$2\cdot10^{68+199i}$|509|8|$-23724188012116+1652718704917\theta$|$(8,3)$|
|74|$2i+1$|74|$10^{168+199i}$|1477|2|$-1235+238\theta$|$(7,4)$|

**定理。** 设 $q$ 为素数。取表中相应行。若整数 $x,y$ 满足
$$
 x^2+s y^2=q^f,\qquad q\nmid y,
$$
则令 $\pi=x+y\theta$，有
$$
 \boxed{[N(\pi-1)]_{10}\mid 2^a5^b f^2.}
$$
相应四个常数依次是 $4\,096\,000$、$320\,000$、$32\,000$、$80\,000$。条件 $q\nmid y$ 明确限制了范围。若 $(x,y)=1$，由范数等式可知这个条件自动满足。$q$ 若为素数必大于 $B$，所以 $(q,B)=1$。

## 3. 如何把任意次幂化成一次

在任意交换环中，若 $20\mid z-1$，$p=2$ 或 $5$，则
$$
 z^{p^e m}-1=(z-1)p^e(m+p w)
$$
对某个环元素 $w$ 成立。先用等比和处理 $e=0$。再令 $z=1+20u$，分别展开 $z^2-1,z^5-1$，有 $(z^p-1)=(z-1)p(1+p v)$，且 $20\mid z^p-1$。归纳即得。

在整数环中取 $e=v_p(f), m=f/p^e$，最后的因子是单位，故增量为 $e$。在 $\mathbb Z[\theta]$ 中，最后的因子的范数模 $p$ 等于 $m^2$，故
$$
 v_p(N(z^f-1))=v_p(N(z-1))+2v_p(f).
$$
应用时底数的相应范数非零。见 [DecimalLift.lean](DecimalLift.lean)、[QuadraticLift.lean](QuadraticLift.lean)。

## 4. 为什么表中数据足够

写 $\beta=c+d\theta$。四行各自满足
$$
 N(\beta)=B^h,\quad (B,d)=1,\quad B\mid d-ct,\quad
 20\mid\beta^{20}-1,\quad
 v_2(N(\beta^{20}-1))\le a,\quad v_5(N(\beta^{20}-1))\le b .
$$
最后两条只需验证各多取一次的幂不整除。余数列用 $10^{930}\equiv1\bmod2177$ 和 $10^{199}\equiv1\bmod2391$ 即可覆盖全部 $i$。这些已由 [QuadraticData.lean](QuadraticData.lean) 和 [QuadraticFamilies.lean](QuadraticFamilies.lean) 对表中具体整数核验。

现在
$$
 d\alpha=t\beta+(d-ct).
$$
因为 $\beta\mid B^h$ 且 $B\mid d-ct$，取 $h$ 次方得 $\beta\mid d^h\alpha^h$。又 $d$ 与 $B$ 互素，故 $\beta$ 与 $d$ 在该环中互素。因此
$$
 \alpha^h=\beta\gamma,\qquad N(\gamma)=q^h,\qquad \gamma\in\mathbb Z[\theta].
$$
同样的论证也适用于 $\pi$。由
$$
 (y-xt)(y+xt)=y^2(1+s t^2)-t^2(x^2+s y^2)
$$
可知 $q$ 整除 $y-xt$ 或 $y+xt$。后一种情形换用共轭，不改变 $N(\pi-1)$。因 $q\nmid y$，上段用 $(q,f,\pi)$ 取代 $(B,h,\beta)$ 得到 $\pi\mid\alpha^f$。

于是 $\pi^h\mid\beta^f\gamma^f$。范数互素推出元素互素，故 $\pi^h\mid\gamma^f$。二者范数同为 $q^{hf}$，商的范数为 1，只能是 $\pm1$。从而
$$
 N(\pi-1)\mid N(\gamma^{20f}-1).
$$
整个消去过程不需要环具有唯一分解性，见 [QuadraticSplit.lean](QuadraticSplit.lean)、[QuadraticNeighbor.lean](QuadraticNeighbor.lean)。

最后 $10^{16}\mid t$，所以 $\alpha^{20h}\equiv1\bmod 10^{16}$。由 $\beta^{20}\gamma^{20}=\alpha^{20h}$ 和表中同余式得 $20\mid\gamma^{20}-1$。又
$$
 N(\beta^{20})N(\gamma^{20}-1)
   =N(\alpha^{20h}-\beta^{20})
   \equiv N(1-\beta^{20})\pmod{10^{16}} .
$$
因为 $a,b<16$，这给出了 $N(\gamma^{20}-1)$ 在 2 和 5 处所需的两个上界。套用第 3 节，定理得证。见 [QuadraticBound.lean](QuadraticBound.lean) 和 [QuadraticFamilies.lean](QuadraticFamilies.lean) 中四个 `bound` 定理。

形式化以整数的范数等式、$q$ 的素性及上述互素条件为输入，输出最后的整除结论。椭圆曲线的解释和把 $D$ 拆成表中指数的步骤没有并入这四个 Lean 定理。
