# 在越过平方的区间里逐项分配不同的素因子

取任意[可行前缀](Progression.md)，沿相应等差数列写
$$
 F_t=1+bx^t=BQ_t,\qquad x=10^h,\quad b=A10^D,\quad m_p=\operatorname{ord}_p(x)\quad(p\mid F_t).
$$
**定理。** 存在只依赖前缀参数的 $c_0,c_1>0$。当 $N$ 充分大时，可以给下列区间的每个下标 $t$ 各选一个素数 $p_t$，使得
$$
 \boxed{\begin{gathered}
 N\le t\le N^2\exp\!\left(\frac{c_1\log N}{\log\log N}\right),\\
 p_t\mid Q_t,\qquad p_t>m_{p_t}>c_0\log N,\qquad
 p_i\ne p_j\quad(i\ne j).
 \end{gathered}} \tag{1}
$$
这里的分配只要求选出的素数互异，允许同一个素数整除其他项。区间的右端与 $N^2$ 之比超过 $\log N$ 的任何固定次幂。[固定倍数区间的结论](Matching.md)对素因子大小的要求更高，第 8 节另给出接近平方时可保留的大小。这里没有证明任何一项是素数。

**证明的思路。** 如果无法分配，就有一组下标，素数总数比下标个数还少。先把每个素数交给这组里最早含它的下标。若在这一项中它已占了大半，那么它以后出现的次数和每次可能占的份额都受限制。由此会有许多项几乎等于一个素数。最后看一个没有分到足够份额的下标 $t$。要靠以前那些几乎等于素数的项补齐它，很多差值 $t-i$ 必须和早先的素数减一有很大的公因数。把这些项的余因子沿等差数列固定下来后，可同时排除绝大部分这样的差值。

## 1. 每个素数后面还能贡献多少

写 $L=\log N$，暂设 $N^2\le T\le N^3$，考虑任一非空 $S\subseteq[N,T]\cap\mathbb Z$。所有估计的常数均与 $S,N,T$ 无关。对 $p\mid F_i$ 定义
$$
 V_p(i)=v_p(F_i)\log p,\quad
 a_p=\min\{v_p(x^{m_p}-1),v_p((-b)^{m_p}-1)\},\quad W_p=a_p\log p .
$$
不整除时令 $V_p(i)=0$。有 $a_p=\min(v_p(F_i),v_p(x^{m_p}-1))$。这是因为模 $p$ 时 $-bx^i=1$，且 $p\nmid m_p$，所以
$v_p((-bx^i)^{m_p}-1)=v_p(1+bx^i)$，再与 $x^{m_p}\equiv1$ 在相应模数下比较。由[旧素因子的行列式估计](OldFactors.md)第 2 节及式 (1)、(2)，写 $m=m_p$，有
$$
 \begin{aligned}
 &\log p\le W_p\ll\sqrt m,\\
 &V_p(i)\ll(m/W_p)(1+L/W_p)^2,\\
 &\sum_{p:\ m_p\le H} V_p(i)\ll H^2 L^2\qquad(1\le H\le N^3),\\
 &m\le i\quad\Longrightarrow\quad V_p(i)\ll i/L .
 \end{aligned} \tag{2}
$$
比较两个命中下标 $i<j$，有 $m\mid j-i$，且
$$
 \min(V_p(i),V_p(j))\le W_p+\log(j-i).
 \tag{3}
$$
事实上，取两个幂次的较小者，模该素数幂有 $x^{j-i}=(-b)^{j-i}=1$。对奇素数提幂，指数最多比 $a_p$ 多 $v_p((j-i)/m)$。

把每个出现在 $S$ 的素数 $p$ 暂时放在第一次命中的位置 $i$。对任何更晚的命中 $j$，$m<j$，由 (2) 有 $V_p(j)/j\ll1/L$。舍去后面这些命中中 $V_p(j)$ 最大的一次后，其余各次由 (3) 及 $j=i+rm$ 得
$$
 \sum_{\substack{j\in S,\ j>i}}\frac{V_p(j)}j
 \ll \frac1L+\frac{(\sqrt m+L)L}{m}.
 \tag{4}
$$
这里将舍去的一次也加回了。若 $m>L^6$，整个右端一致为 $o(1)$。

若 $V_p(i)\ge\frac12\log F_i$，则有较强的逐项估计
$$
 \boxed{m\gg iL,\qquad m\gg i W_p,\qquad
       \frac{V_p(i+rm)}{i+rm}\ll\frac1{ri}\quad(1\le r,\ i+rm\le T).} \tag{5}
$$
第一条由[旧素因子式 (1)](OldFactors.md)得到。若 $m\le i$ 已矛盾，若 $i<m\le i^2$ 则 $i\ll m/L$，若 $m>i^2$ 则直接成立。第二条在 $W_p<L$ 时沿用第一条，其余用 (2)。最后，若 $V_p(i+rm)\le W_p+3L$，前两条已足够。否则由 (3) 有 $W_p\gg i$，这时在后项用 (2) 得 $V_p(i+rm)\ll m/i$，结论相同。此处包含后项指数特别高的情形。

## 2. 若分配失败

固定充分小的绝对常数 $\eta>0$，使
$$
 D_0=\operatorname{lcm}(1,2,\ldots,\lfloor\eta L\rfloor)\le N^{1/100}.
$$
可行性可由 $\sum_{p\le z}\log p\ll z$ 再对素数幂求和得到。前一估计只需用 $\prod_{k<p\le2k}p\mid\binom{2k}k\le4^k$ 再按二进制区间相加。

只允许选 $m_p>\eta L$ 的素数。因 $p>m_p$，当 $N$ 足够大时它们均不整除 $B$。若分配失败，由有限婚配定理，可取非空的 $S$ 使这组下标中所有允许的素数合起来少于 $|S|$ 个。仍按最早命中来放置。把 $S$ 分为三类。

* $U$ 中的下标没分到素数，或只分到一个 $p$ 且 $V_p(i)<\frac12\log F_i$。记 $K=|U|$，则 $K\ge1$。
* $J$ 中的下标只分到一个 $p_i$ 且 $V_{p_i}(i)\ge\frac12\log F_i$。
* 其余下标至少分到两个素数。因为总共少于 $|S|$ 个，超出每个非空位置第一份的素数总数至多 $K-1$。这些下标合计分到至多 $2(K-1)$ 个素数。

把所有允许的、没有放在 $J$ 的素数合成集合 $\mathcal A$，则 $|\mathcal A|\le3K$。在 $U$ 的每个下标 $t$ 上，去掉分给本行的素数以及所有周期 $\le L^6$ 的素数，剩余对数除以 $t$ 仍至少是某个正常数，由 (2) 可知。再把这些下标相加，由 (4)，来自 $\mathcal A$ 的剩余贡献为 $o(K)$。于是存在仅依赖前缀的 $c_*>0$，满足
$$
 c_*K\le\sum_{t\in U}\sum_{\substack{i\in J\\i<t}}\frac{V_{p_i}(t)}{t}.
 \tag{6}
$$
对每个 $i$，按 (5)，右侧至多累加 $K$ 个不同 $r$ 的 $O(1/(ri))$。所以
$$
 K\ll L\log(2K),\qquad K\ll L\log L . \tag{7}
$$
第二个估计可先由 $\log(2K)\ll\sqrt K$ 得 $K\ll L^2$ 再代回。

## 3. 在大多数只分到一个主要素数的位置上固定余因子

对 $i\in J$ 写
$$
 F_i=p_i^{e_i}R_i,\qquad e_i=v_{p_i}(F_i),\qquad p_i\nmid R_i .
$$
由[两个对数的估计](Matching.md#3-用到的两条赋值估计)式 (9)，在每个区间 $[i,2i]$ 的第一项使用同一论证，得到
$$
 \log(2R_i)\gg i/\log p_i . \tag{8}
$$
该式的证明只需 $p_i\ge5$ 且 $p_i\ne5$，不需要 $p_i$ 大于 $i$ 的某个固定次幂。由 (2)、(4)、(5)、(7)，
$$
 \sum_{i\in J}\frac{\log(2R_i)}{i}\ll L^{15}. \tag{9}
$$
逐项说明如下。所有周期 $\le L^6$ 的素数由 (2) 给出 $O(L^{14})$ 的单项对数上界，再乘 $\sum_{i\le T}1/i\ll L$。较大周期中，来自 $\mathcal A$ 的合计为 $o(K)$。其余来自更早的 $j\in J$，每个 $j$ 给出 $O(L/j)$，合计 $O(L^2)$。最后 $\log 2$ 的项总共为 $O(L)$。

以下取任一 $I=2^kN\le T$，只考察 $I\le i<2I$ 且 $i\in J$ 的位置。允许在每段舍去 $O(I/L^4)$ 个位置。所有舍去的位置对 (6) 中任一个固定 $t$ 合计贡献 $O(L^{-3})$，因为一共 $O(L)$ 段，(5) 的每项为 $O(1/I)$。

先舍去 $R_i$ 中含有某个较早的 $p_j,\ j\in J$ 的位置。若 $\log p_j\le L^8$，(8)、(9) 给出全局至多 $O(L^{23})$ 个这样的 $j$。它们各命中本段至多 $O(1+I/N)$ 个位置，因 $m_{p_j}\gg jL$。若 $\log p_j>L^8$，命中本段的较晚位置时必有 $m_{p_j}\le2I$，故命中次数为 $O(I/m_{p_j})$。而 $m_{p_j}\gg j\log p_j$，对 $j$ 求和得 $O(I/L^7)$。这两类都在允许量内。

剩下的 $R_i$ 只用到 $\mathcal A$ 和周期 $\le\eta L$ 的素数。若某个 $p\in\mathcal A$ 有 $m_p>L^6$，舍去其所有命中，代价至多 $O(K(1+I/L^6))=O(I/L^4)$。留下的所有可能素数构成固定集合 $\mathcal P$，大小 $O(L^2)$，因为周期 $\le\eta L$ 的素数都整除 $\prod_{m\le\eta L}(x^m-1)$。由 (2) 还有 $\log(2R_i)\ll L^{14}$，结合 (8) 与 $\log F_i\ll i$ 得 $e_i\ll L^{14}$。

## 4. 用少量同余条件读出 $R_i$

这一节把留下的位置放进一批同余类中。每个类附带一个固定的 $R$，只要求每个留下的 $i$ 至少落入一个标注正确的类。重复覆盖或类中存在不适用的下标都不会影响上界。

对每个 $p\in\mathcal P$，$p^e\mid F_i$ 的下标若存在，构成一个同余类，模数为
$$
 d_{p,e}=\operatorname{ord}_{p^e}(x)
        =m_p p^{\max(0,e-v_p(x^{m_p}-1))}.
$$
最后一式由奇素数提幂得到。令 $Y=L^{12}$。一旦 $d_{p,e}>Y$，只舍去对应的第一次超过 $Y$ 的同余类，后面的类都是它的子集。总代价 $O(L^2(1+I/Y))$。所以计算 $R_i$ 时，只用模数 $\le Y$ 的命中。相同素数的各个非空类按包含关系嵌套，相同模数只出现一种余数。

把每个这样的模数拆成素数幂。至多为 $\eta L$ 的部分由 $i\bmod D_0$ 确定。对每个更大的素数幂 $q^d>\eta L$，列出它在上述模数分解中实际出现的所有投影余数，去掉重复项。设这样的数目为 $b(q^d)$。则
$$
 \sum_{\eta L<q^d\le Y}\frac{b(q^d)}{q^d}\ll\log L. \tag{10}
$$
事实上来自 $m_p$ 的大素数幂只可能出现在 $p\in\mathcal A$，每个 $m_p\le L^6$ 最多含常数个这样的整素数幂。对同一个 $p$，所有更高次命中的投影相同。这一部分至多 $O(K/L)$。来自提幂的 $p^a$ 模数，每个 $p^a$ 至多多出一种余数，故这一部分至多 $\sum_{j\le Y}1/j=O(\log L)$。

对每个底数 $q$，考察实际满足的投影条件，若非空，只记录幂次最高的一条。低次条件是否满足可直接比较余数，更高次的都不满足。由此和 $i\bmod D_0$ 就能判定全部条件，读出 $R_i$。只要我们记录的确实是该下标的选择，就能恢复正确的值。

若一个下标满足至少 $s=\lceil C\log L\rceil$ 个不同底数的条件，则任选其中 $s$ 个。由中国剩余定理和 (10)，这样的下标至多有
$$
 \frac{I}{s!}\left(\sum_{q^d}\frac{b(q^d)}{q^d}\right)^s
 +\exp(O((\log L)^2)).
$$
后一项来自每个同余类的至多一个端点误差，所有可能的条件数是 $L^{O(1)}$。选足够大的固定 $C$，代价为 $O(I/L^4)$，也舍去它们。

枚举至多 $s$ 种不同底数的记录以及 $i\bmod D_0$，只对记录的相等条件取交集，不必删除落在更多条件中的点。标注的 $R$ 按该记录中未选的条件均不满足来计算，同底数的低次条件仍须按余数恢复。丢弃不相容的记录。设这些同余类的模数分别为 $d_\nu$，则
$$
 \#\{\nu\}\le N^{1/50},\qquad d_\nu\le N^{1/50},\qquad
 \sum_\nu\frac1{d_\nu}\le L^{C_2} \tag{11}
$$
对某个固定 $C_2$ 成立。前两条来自 $D_0\le N^{1/100}$ 和 $Y^{O(\log L)}=N^{o(1)}$。第三条固定一组不同底数的记录，先合成模其素数幂乘积的一类，再按 $D_0$ 分开，所有非空交集的密度之和恰为原类的密度。对所有组求和，至多是 (10) 左边的指数。每个 $d_\nu$ 的全部素因子都不超过 $Y$。

还可以舍去 $e_i\ge2$ 的位置。固定 $R$ 和 $e=e_i\ge2$，在本段中每个模 $e$ 的余数至多有一个 $i$。否则 $i<j$ 且 $i\equiv j\bmod e$ 给出
$$
 R\big((p_i x^{(j-i)/e})^e-p_j^e\big)=x^{j-i}-1.
$$
两个不同正整数的 $e$ 次幂之差至少为较大底数的 $e-1$ 次幂。为直接比较两边，先限制在 $I\le i<j<2I$，此时 $j-i<i$。因为 $Rp_i^e=F_i>x^i$，
$$
 R(p_i x^{(j-i)/e})^{e-1}
 > x^{(e-1)j/e}\ge x^{j-i}.
$$
矛盾。由 (11) 和 $e\ll L^{14}$，本段这样的下标至多 $N^{1/50}L^{O(1)}$。以后可用 $F_i=R_i p_i$，因而 $\log p_i\gg i$。

## 5. 筛掉大部分差值的两个初等工具

先给出所用筛法。对 $D\ge2$ 和若干不超过 $D$ 的素数 $\mathcal L$，在一个长度 $H$ 的整数区间里，对每个 $\ell\in\mathcal L$ 各禁止一个模 $\ell$ 的余数。剩余个数至多
$$
 H/G+O(D^4),\qquad
 G=\sum_{\substack{d\le D,\ d\mid\prod_{\ell\in\mathcal L}\ell}}\frac1{\varphi(d)} . \tag{12}
$$
用中国剩余定理把禁止的类同时平移到 0。令 $\mathcal D$ 是 $G$ 的求和集合，取实权重 $\lambda_d$，$\lambda_1=1$。对未筛掉的点 $n$，有 $(\sum_{d\in\mathcal D,\ d\mid n}\lambda_d)^2=1$。把平方在全区间上求和，主项除以 $H$ 为
$$
 \sum_{d,e\in\mathcal D}\frac{\lambda_d\lambda_e}{\operatorname{lcm}(d,e)}
 =\sum_{r\in\mathcal D}\varphi(r) y_r^2,\qquad
 y_r=\sum_{r\mid d,\ d\in\mathcal D}\lambda_d/d .
$$
取 $y_r=\mu(r)/(\varphi(r)G)$，反演得 $\lambda_d=d\sum_{d\mid r,\ r\in\mathcal D}\mu(r/d)y_r$，故 $\lambda_1=1,\ |\lambda_d|\le d$。主项为 $H/G$，误差至多常数乘 $(\sum_d|\lambda_d|)^2\ll D^4$。

还有
$$
 G\ge\left(\sum_{n\le D}1/n\right)
 \prod_{\substack{\ell\le D,\ \ell\ {\rm prime}\\\ell\notin\mathcal L}} (1-1/\ell).
 \tag{13}
$$
这是因为按允许参与筛选的不同素因子的乘积 $d$ 对 $n$ 分组。对每个这样的素因子 $\ell$，正幂的倒数和是 $1/(\ell-1)$。未参与的素因子可取任何非负幂。将这两类幂次限制放宽后即得 (13)。还会用到
$\prod_{\ell\le Z,\ \ell\ {\rm prime}}(1-1/\ell)^{-1}\ll\log(2Z)$。把每个 $\ell^{-1}$ 改为 $\ell^{-1-1/\log Z}$，新乘积不超过 $\sum_{n\ge1}n^{-1-1/\log Z}\ll\log(2Z)$。新旧乘积的对数差为 $O(1)$，因为第 2 节的素数估计给出 $\sum_{\ell\le Z,\ \ell\ {\rm prime}}(\log\ell)/\ell\ll\log(2Z)$。

第二个工具是对 $Z\ge2$ 的一致估计
$$
 \sum_{\substack{\ell>Z^{24}\ {\rm prime},\ \ell\nmid x\\
    \operatorname{ord}_\ell(x)\text{ 的素因子均不超过 }Z}}\frac1\ell\ll_x1.
 \tag{14}
$$
在 $X<\ell\le2X,\ X\ge Z^{24}$ 中，阶小于 $X^{1/3}$ 的素数只有 $O_x(X^{2/3})$ 个，因为都整除 $\prod_{j\le X^{1/3}}(x^j-1)$。其余被计入的 $\ell$ 满足
$$
 \sum_{\substack{q\le Z\ {\rm prime},\ a\ge1\\q^a\le X^{1/4},\ q^a\mid\ell-1}}\log q\ \ge\ \tfrac16\log X.
$$
若未截断，阶整除 $\ell-1$ 给出至少 $\frac13\log X$。若丢掉某个素数的高次幂，单该素数保留下来的各层就已给出至少 $\frac14\log X-\log Z$。

对每个 $d=q^a\le X^{1/4}$，这一段中 $\ell\equiv1\bmod d$ 的素数个数为 $O(X/(d\log X))$。对 $\ell=1+kd$ 中的 $k$ 用 (12)、(13)，取 $D=X^{1/10}$ 及所有 $\le D$ 且不等于 $q$ 的素数即可。由
$\sum_{q\le Z,\ q\ {\rm prime}}\sum_{a\ge1}(\log q)/q^a\ll\log(2Z)$，
这段剩余素数的个数为 $O(X\log(2Z)/(\log X)^2)$。除以 $X$ 后从 $Z^{24}$ 起按二进制区间求和即得 (14)。

## 6. 回到没有分到足够份额的位置

固定 $t\in U$。在第 4 节留下的每个 $i$ 上有 $F_i=R_i p_i$，且 $p_i$ 只出现一次。这里若 $p_i\mid F_t$ 且 $i<t$，则
$$
 t-i=r m_{p_i},\qquad m_{p_i}\mid p_i-1 .
$$
特别是 $i\ll\sqrt t$，因 $\log p_i\gg i$ 且 $W_{p_i}\ll\sqrt{m_{p_i}}$。式 (5) 还说明 $r>L^3$ 的所有项在这个 $t$ 上合计只贡献 $O(L^{-2})$。以下只看 $r\le L^3$。

令 $Z=L^{C_2+20}$，其中 $C_2$ 取 (11) 的常数。令 $\mathcal L$ 由满足下式的所有素数 $\ell$ 组成。
$$
 Z^{24}<\ell\le D=N^{1/10},\qquad \ell\nmid x,\qquad
 \operatorname{ord}_\ell(x)\text{ 有一个超过 }Z\text{ 的素因子}.
$$
如果 $\ell\mid t-i$，那么 $\ell\nmid r$，所以 $\ell\mid m_{p_i}$，从而
$$
 i\equiv t\bmod\ell,\qquad F_i\equiv R_i\bmod\ell . \tag{15}
$$
用 (11) 任意一个标注正确的类，把 $R_i$ 换成其标注 $R$，记模数为 $d_\nu$。有 $(\ell,d_\nu)=1$。式 (15) 的第一个条件把它进一步限在一个模 $\ell d_\nu$ 的类。在这个类中，$F_i=1+bx^i$ 模 $\ell$ 的周期为
$$
 \operatorname{ord}_\ell(x)/\gcd(\operatorname{ord}_\ell(x),\ell d_\nu)> Z
$$
（$N$ 足够大时 $\ell>b$）。因为 $\ell$ 不整除这个阶，而 $d_\nu$ 的所有素因子都小于 $Z$。命中 $R$ 的位置至多是每一周期内的一个。故本段满足两条的下标个数至多为 $I/(\ell d_\nu Z)+1$。对 (11) 中所有类和所有 $\ell$ 求和，得到
$$
 O(I L^{C_2+1}/Z+N^{1/50}D)=O(I/L^4).
$$

剩下的 $i$ 全部满足 $i\not\equiv t\bmod\ell$ 对每个 $\ell\in\mathcal L$。由 (13)、(14) 和第 5 节的素数乘积估计，$G\gg\log D/\log Z\gg L/\log L$。用 (12) 即得这段还可能有贡献的位置至多为
$$
 O(I\log L/L).
$$
因此每个可能的二进制区间通过 (5) 对这个 $t$ 贡献 $O(\log L/L)$。连同先前舍去的所有项，存在固定常数 $C_3$，使得
$$
 \sum_{\substack{i\in J\\i<t}}\frac{V_{p_i}(t)}t
 \le C_3\left(1+\log\frac{T}{N^2}\right)\frac{\log L}{L}+O(L^{-2}). \tag{16}
$$
这里用了 $N\le i\ll\sqrt t$，所以区间数至多为 $O(1+\log(T/N^2))$。该限制只用于仍保留的项。

## 7. 结束证明

取 $T=N^2\exp(c_1L/\log L)$，固定 $0<c_1<c_*/(2C_3)$。当 $N$ 充分大时 (16) 对每个 $t\in U$ 都严格小于 $c_*$，与 (6) 矛盾。故可作分配，且 $c_0=\eta$。不需要对 $Q_t$ 的合数性作任何假设。

## 8. 区间长度与素数大小同时变化

固定 $0<\varepsilon\le1$ 和 $C\ge2$，把区间改成
$$
 N\le t\le C N^{2-\varepsilon}.
$$
这时可要求每个被选素数满足
$$
 p_t>m_{p_t}>c_{\varepsilon,C}N^{\varepsilon/2}\sqrt{\log N} . \tag{17}
$$
尤其 $\varepsilon=1$ 时，给 $[N,CN]$ 中每一项分配的素数可全部超过 $c_C\sqrt{N\log N}$。

只需前两节的分析。写 $T=CN^{2-\varepsilon}$，将允许的素数改为 $m_p>H=c_{\varepsilon,C}N^{\varepsilon/2}\sqrt L$。反设有违反婚配条件的集合 $S$，取元素个数最少的一个，则每个允许的素数至少在 $S$ 中出现两次。否则删除独含它的下标仍然违反条件。仍按第 2 节分为 $U,J$ 和其余下标，保留 $\mathcal A$ 的定义。

对 $i\in J$，因 $p_i$ 还在后面出现，(5) 给出 $\log p_i\ll T/i$。于是 (8) 给出
$$
 \log R_i\gg i^2/T\ge N^\varepsilon/C
$$
（省略常数项只改变隐含常数）。而由[旧素因子式 (1)](OldFactors.md)按二进制区间求和，每个 $i$ 的禁用素数贡献至多为
$$
 O\left(\frac{H^2 L^2}{\log^3(2H)}\right)
 = O_\varepsilon(c_{\varepsilon,C}^2 N^\varepsilon).
$$
取 $c_{\varepsilon,C}$ 足够小，使这部分最多占 $J$ 上每行 $\log R_i$ 的一半，也最多占 $U$ 上每行 $\log F_i$ 的四分之一。$\varepsilon=1$ 时仍可如此选择。

把 $U,J$ 中每行未分给本行的允许素数的对数贡献除以下标再相加。下界为
$$
 \gg K+\sum_{i\in J}i/T.
$$
另一方面，(4) 给出 $\mathcal A$ 的贡献 $o(K)$，(5) 给出各个 $p_i,\ i\in J$ 的贡献之和至多为 $O(\sum_{i\in J}L/i)$。因为 $TL/i^2\le CL/N^\varepsilon=o(1)$，两界矛盾。故 (17) 成立。

另有[在大素因子中作无穷选择](Radical.md)的版本。它从额外的去重乘积下界出发，允许对所有充分大的下标同时选取，且所选素因子都只出现一次。

本页是纸面证明。第 3 节引用的两个对数估计见 [Bugeaud，定理 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C29F69887B6E1FDAFA5557110BBA8433/S0010437X02000416a.pdf/linear-forms-in-two-m-adic-logarithms-and-applications-to-diophantine-problems.pdf#page=4) 及[参数代入](Matching.md#3-用到的两条赋值估计)。尚未在 Lean 中验证 (1) 或 (17)。
