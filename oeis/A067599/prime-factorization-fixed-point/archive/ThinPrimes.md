# 能挡住上述构造的素数还剩多少

对[两族固定前缀的因子表定理](OuterCover.md)中的每一族，令 $\mathcal E_A$ 为全部满足下列条件的素数 $p$ 的集合。

* $p$ 确实整除过一项 $Q_t$。
* $p$ 不属于该定理第 1 至 3 条中任意一条。

计数中的分母是**全部素数**。有
$$
 \boxed{
 \limsup_{X\to\infty}\frac{\#\{p\in\mathcal E_A:p\le X\}}{\pi(X)}
 \le\begin{cases}
     0.09531,& A=37,\\
     0.16326,& A=74.
   \end{cases}
 } \tag{1}
$$
把计数换成 $\sum_{p\le X,\ p\in\mathcal E_A}\log p$，分母换成 $X$，结论相同。这里的分析不需要 GRH。若对第 5 节的数域采用 GRH，还可把定理中的可避开素数集合扩大，使剩余集合 $\mathcal E'_A$ 满足
$$
 \boxed{\qquad \#\{p\in\mathcal E'_A:p\le X\}\ll X^{9/10}\log X .\qquad} \tag{2}
$$
在这个版本中，$\mathcal E'_A$ 的素数倒数之和收敛。

以上为纸面证明。(1) 或 (2) 都没有保证能同时避开所有剩余素数，甚至没有估计它们各自所排除的下标比例 $1/m_p$ 的总和。它们也不表示商为素数的概率。

## 1. 大多数剩余素数的 $p-1$ 只能由较小的素数相乘得到

令 $x=10^H,\ y=-A10^D$。这两个数乘法独立，因为 $37\mid A$ 而 $37\nmid x$。对有命中的素数 $p>B$，有 $m=m_p=\operatorname{ord}_p(x)$，$y$ 模 $p$ 属于 $x$ 生成的群。

由[重复量估计第 2 节](Overlap.md#2-先把会重复的素数幂放在一起)
$$
 \sum_{\substack{p>B\ \text{有命中}\\m_p\le T}}\log p\ll T^{3/2} .\tag{3}
$$
证明只需把 $\lfloor\sqrt T\rfloor+1$ 行、同样多列的 $x^i y^j$ 放入至多 $T$ 个剩余类。必有一对重合，给出 $p\mid x^{u_+}y^{v_+}-x^{u_-}y^{v_-}$，$|u|,|v|\le\sqrt T$，$(u,v)\ne(0,0)$。至多 $O(T)$ 个这样的非零整数，每个的对数大小是 $O(\sqrt T)$。

固定充分小的 $\epsilon>0$。由 (3)，在 $X/2<p\le X$ 中，除总对数权重 $o(X)$ 的素数外，有命中的 $p$ 满足
$$
 m>p^{2/3-\epsilon},\qquad I_p=(p-1)/m<p^{1/3+\epsilon}.
$$
若 $p-1$ 有素因数大于 $p^{1/3+2\epsilon}$，它必须整除 $m$。于是 $q=P^+(m)>p^{1/3+2\epsilon}$，对充分大的 $p$ 就有
$$
 q>Q_*,\qquad I_p< q^{1-3/\log\log q}.
$$
该素数被[因子表定理](OuterCover.md)列入可避开的一类。因此只需估计
$$
 P^+(p-1)\le X^a,\qquad a=1/3+2\epsilon . \tag{4}
$$

## 2. 对 $p-1$ 的素因数逐个加权

固定 $h\ge1$ 和模 $h$ 的一个单位类 $c$。本节证明，对 $1/4<a<1/2$，满足 (4) 且 $p\equiv c\bmod h$ 的素数在 $X/2<p\le X$ 中的对数权重至多为
$$
 \left(\frac{a}{1/2+a}+\log(1/2+a)+o(1)\right)
 \frac{X}{2\varphi(h)} . \tag{5}
$$
只用[Bombieri–Vinogradov 定理，见 Theorem 1.3](https://scholar.harvard.edu/files/pspark/files/bv.pdf#page=5)以及素数倒数和公式。这里采用的平均定理形式是，任意固定 $\eta>0,\ K>0$ 时，模数 $d\le X^{1/2-\eta}$ 上，素数对数权重的算术级数误差对单位类取最大值，然后对 $d$ 求和，结果为 $O_{\eta,K}(X/(\log X)^K)$。从含素数幂的形式去掉高次幂只需对每个模数付出 $O(\sqrt X\log^2 X)$。

### 有限步的随机选择

取 $0<b<1/2-a$。起初 $N=p-1$，每一步在当前的 $N$ 中以
$$
 \Pr(\ell)=\frac{v_\ell(N)\log\ell}{\log N}
$$
选一个素因数 $\ell$，再将 $N$ 除以 $\ell$。记 $s$ 为已选素数的对数之和除以 $\log X$。当 $s\ge b$ 或已选 $k$ 次时停下，其中 $k$ 固定。停下之前始终有 $N\gg X^{1-b}$。若 (4) 成立，全部选取必定在 $\ell\le X^a$ 范围内。

先去掉 $\ell\le X^\xi$ 的选择，$\xi>0$ 充分小且固定。平均而言因此漏掉的对数权重为 $O_{b,h}(k\xi X)+o(X)$。确实，各步选中这些素数的概率至多为
$$
 \frac{O_b(1)}{\log X}\sum_{\ell\le X^\xi}v_\ell(p-1)\log\ell .
$$
对 $\ell^j\le X^{1/2}$，由 [Brun–Titchmarsh 不等式](https://ems.press/content/serial-article-files/39043#page=5)，满足 $p\equiv1\bmod\ell^j$ 的素数总对数权重至多 $O(X/\varphi(\ell^j))$。求和用 $\sum_{\ell\le X^\xi}\log\ell/(\ell-1)\le \xi\log X+O(1)$ 以及 $j\ge2$ 部分收敛。若某个 $\ell\le X^\xi$ 的幂超过 $X^{1/2}$ 且整除 $p-1$，则先取该素数的最小这种幂，直接计数只有 $O(X^{1/2+\xi})$ 个可能的 $p$。

也可去掉满足 $\ell^2\mid p-1$ 对某个 $\ell>X^\xi$ 成立的全部 $p$。这些整数的总数至多为 $\sum_{d>X^\xi}X/d^2=o(X/\log X)$。余下的选择互不相同，且 $\ell$ 不整除 $h$。

### 对所有选法取平均

写 $t_i=\log\ell_i/\log X,\ s_j=t_1+\cdots+t_j,\ s_0=0$。对每条没有被去掉的选取路径，其概率为
$$
 (1+O_{b,k}(1/\log X))\prod_i\frac{t_i}{1-s_{i-1}}.
$$
计算上界时，把每条路径的 $p$ 扩大为全部满足 $p\equiv c\bmod h$ 和 $\prod_i\ell_i\mid p-1$ 的素数。模数 $h\prod_i\ell_i\le h X^{a+b}$，因为最后一步之前 $s<b$。同一个模数至多出现 $k!$ 次。所有路径的权重有固定上界，故可同时使用平均定理，误差为 $o(X)$。主项在除以 $X/(2\varphi(h))$ 后由
$$
 \sum_{X^u<\ell\le X^v}\frac{\log\ell}{(\ell-1)\log X}\longrightarrow v-u
 \qquad(0<u<v\le a)
$$
变为迭代积分，测度为 $\prod_i dt_i/(1-s_{i-1})$。相等素数的对角项可以忽略，因为单点质量趋于零。对固定 $k$ 先让 $X\to\infty$ 再让 $\xi\downarrow0$，得到每步在 $[0,a]$ 积分，停止条件同上。

### 积分的值

未到停止线而连续选取 $k$ 次的积分至多为 $(b/(1-b))^k/k!$，由 $s_k<b$ 的单纯形体积得到。因此可以令 $k\to\infty$。从状态 $s$ 开始的总积分 $f(s)$ 满足
$$
 f(s)=1\quad(s\ge b),\qquad
 (1-s)f(s)=\int_s^{s+a} f(t)\,dt\quad(0\le s<b).
$$
因 $b<a$，右端等于 $\int_s^b f(t)\,dt+s+a-b$。得到 $f(b-)=a/(1-b)$，微分得 $(1-s)f'(s)=1$，故
$$
 f(0)=a/(1-b)+\log(1-b).
$$
令 $b\uparrow1/2-a$ 得 (5)。

## 3. 加上命中所要求的幂剩余

令 $\epsilon\downarrow0$，第 2 节的因子趋于
$$
 \rho=2/5+\log(5/6)=0.2176784432\ldots .
$$
有限个固定模数的单位类可分别使用 (5)。

**第二族。** $H=199$ 是奇数。若 10 模 $p$ 是平方，则 $y$ 也必须是平方。由[两个平方类](HitDensity.md#2-算出域的次数)，10 和 $y$ 给出独立的二次特征，故允许的单位类占 $3/4$。上界为 $3\rho/4<0.16326$。

**第一族。** $H=930=2\cdot3\cdot5\cdot31$，$y$ 必须是平方，平方类为 $-370$。其二次特征与模 $465=3\cdot5\cdot31$ 的单位类独立，因为 $37$ 整除这个二次特征的导子且不整除 465。写 $d=\gcd(p-1,465)$。

* 若 $5,31$ 都不整除 $p-1$，符合条件的单位类合计占 $\tfrac12\cdot\tfrac34\cdot\tfrac{29}{30}$，应用 (5)。
* 若 $5$ 或 $31$ 整除 $p-1$，舍去光滑性条件，要求 $y$ 为 $2d$ 次幂。在每个给定模 465 的单位类中，满足该条件的素数比例为 $1/(2d)$。这是固定数域的 Chebotarev 定理。具体地，$\mathbb Q(\zeta_{465},y^{1/(2d)})$ 在 $\mathbb Q(\zeta_{465})$ 上次数为 $2d$，因为在 37 上方的素理想处 $v(y)=1$，可用 Eisenstein 判别。指定的单位类作用在 $2d$ 次单位根上为恒等，$2d$ 个提升中恰一个固定某个根，且这时固定所有根。固定根的条件在共轭下保持不变。参见[命中素数的分裂条件](HitDensity.md#1-有限层的上界)。

在模 $l$ 的单位类上，对 $l\mid465$，以 $1/(l-1)$ 的比例出现乘数 $1/l$，其余乘数为 1，平均为 $1-1/l$。故第一族总上界为
$$
 \frac12\left\{\frac34\frac{29}{30}\rho+
 \frac23\left(\frac45\frac{30}{31}-\frac34\frac{29}{30}\right)\right\}
 =0.0953062851\ldots <0.09531 .
$$
对二倍区间求和，然后分部求和并用素数定理，就得到 (1)。

## 4. 在额外假设下，扩大可避开的范围

以下使用第 5 节所列数域上的 GRH。取固定的 $0<\theta<1/4$。在[因子表定理](OuterCover.md)的全部准许条件之外，还允许加入任意有限多个有命中的素数，只需
$$
 q=P^+(m_p)>Q'_\theta,\qquad I_p=(p-1)/m_p\le p^\theta . \tag{6}
$$
$Q'_\theta$ 充分大且固定。两族前缀保持不变。以下证明 (6) 时只计未被原来第 3 条包含的素数，记这一集合为 $\mathcal B_\theta$，取 $Q'_\theta$ 充分大使
$$
 q\le I_p^2\qquad(p\in\mathcal B_\theta).
$$
将证明
$$
 \sum_{p\in\mathcal B_\theta}\frac{50^{\omega(m_p)}}{m_p}<\infty . \tag{7}
$$
这样在原有构造中，把所有所需模数的素数幂坐标一起列入，先只依前面的条件分配质量。最后由[质量放大界 (4)](OuterCover.md#4-给同一个模数允许许多额外的禁用类)，加入新表所需删除的质量至多为 (7) 中相应部分。提高 $Q'_\theta$ 可以使其小于 $\delta/4$，因为 $p\ge q$，而原来剩下的质量至少为 $\delta/2$。

## 5. 使用的数域估计

下文对所有
$$
 K_{I,d}=\mathbb Q\left(\zeta_{dI},x^{1/I},y^{1/I}\right)
$$
采用 [Grenié 和 Molteni 的素理想定理误差界，推论 1.3](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=3)，假设相应 Dedekind ζ 函数的 GRH。可参见[外部正式声明](https://github.com/openai/math/blob/main/lean/docs/384.md)和[独立的复核记录](https://math.uwaterloo.ca/~mrubinst/openai_erh/)。这里没有在项目内导入或重放其证明。与[两种幂剩余的估计](IndexCover.md#3-命中使得两个数同时是幂剩余)同理，在 $X/2<p\le X$ 中，满足 $I_p=I,\ d\mid m_p$ 的命中素数个数至多为
$$
 \ll \frac{X}{\varphi(dI) I^2\log X}+\sqrt X\log X ,
 \qquad dI\le X . \tag{8}
$$
的确，$dI\mid p-1$ 且 $x,y$ 都是模 $p$ 的 $I$ 次幂，故除去固定的分歧素数以及整除 $dI$ 的素数外，$p$ 在此域完全分裂。后者不可能满足 $dI\mid p-1$。

核对次数的下界。由 [Kummer 次数公式](https://arxiv.org/pdf/math/9912250#page=4)，在分圆域上的次数为 $I^2$ 除以使 $x^{a/I}(y^{1/I})^b$ 属于分圆域的模 $I$ 指数对个数。若它属于分圆域，乘其复共轭得到的数为全实数，$I$ 次幂为有理数，所以再平方即得有理数。比较 37 处和 5 处的赋值，得到 $I\mid4b,\ I\mid4Ha+4Db$。至多有 $16H$ 个选择。根判别式的对数为 $O(\log X)$，理由见[同一判别式估计](IndexCover.md#3-命中使得两个数同时是幂剩余)，因为 $x,y$ 都固定。用完全分裂的素数在素理想和中的贡献便得 (8)。

## 6. 证明带权收敛

记 $L=\log X$，在 $X/2<p\le X$ 上求和。取固定 $\eta>0$ 满足 $2\theta+\eta<1/2$。存在固定整数 $C=C_\eta$，使所有 $m\le X$ 均有
$$
 50^{\omega(m)}\le 50\sum_{\substack{d\mid m\\d\le X^\eta}}C^{\omega(d)}. \tag{9}
$$
只需取最小的 $\lfloor\eta\omega(m)\rfloor$ 个不同素因数的乘积作 $d$。其对数至多为 $\eta\log m$，取 $C\ge50^{2/\eta}$ 即可。用欧拉乘积有
$$
 \sum_{d\le X^\eta}C^{\omega(d)}/\varphi(d)\ll_C L^C,\qquad
 \sum_{d\le X^\eta}C^{\omega(d)}\ll_C X^\eta L^C.
$$
确实 $\sum_{j\ge1}1/\varphi(l^j)=l/(l-1)^2$。

取固定整数 $K>C+10$。当 $I_p>L^K$，用 $1/m_p\ll I_p/X$，按 (9) 展开，并对每个 $d,I$ 使用 (8)。由 $\varphi(dI)\ge\varphi(d)\varphi(I)$，得到本段对 (7) 的贡献至多为
$$
 \ll L^{C-1}\sum_{I>L^K}\frac1{I\varphi(I)}
       +X^{2\theta+\eta-1/2} L^{C+1}\ll L^{-3}.
$$
第一项可用 $I/\varphi(I)\ll\log(2I)$。

若 $I_p\le L^K$，因 $q\le I_p^2$，$p-1$ 的全部素因数不超过 $L^{2K}$。令 $\sigma=1-1/(4K)$，这些 $p-1$ 的个数至多
$$
 X^\sigma\prod_{l\le L^{2K},\ l\ {\rm prime}}(1-l^{-\sigma})^{-1}
 \le X^\sigma\exp(O_K(L^{1/2})) .
$$
用 $50^{\omega(m)}=X^{o(1)}$（由 $\omega(m)!\le m$），每一项的权重至多 $X^{-1+o(1)}$。故这部分也是可求和的。对 $X=2^j$ 求和，(7) 得证。

## 7. 剩余素数的幂次上界

固定 $\theta=1/5$。若 $m_p\le X^{3/5}$，(3) 给出 $O(X^{9/10}/\log X)$ 个本段的命中素数。若 $m_p>X^{3/5}$，则 $I_p\le X^{2/5}$。其中 $P^+(m_p)\le Q'_\theta$ 时，$m_p$ 只有 $O((1+\log X)^{\pi(Q'_\theta)})=X^{o(1)}$ 个可能值。每对 $m_p,I_p$ 确定 $p$，这部分只有 $X^{2/5+o(1)}$ 个可能值。

其余的剩余素数必须满足 $I_p>(X/2)^{1/5}$。在 (8) 取 $d=1$，求和得到
$$
 \ll\frac X{\log X}\sum_{I>(X/2)^{1/5}}\frac1{\varphi(I) I^2}
             +X^{2/5}\sqrt X\log X
 \ll X^{9/10}\log X .
$$
二倍区间求和即得 (2)。这一段利用了两个不同来源的估计，分界 $3/5$ 使 (3) 和 (8) 误差的幂次相同。
