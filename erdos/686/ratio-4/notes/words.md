# 同时检验许多位置

这是[长度有界论证](finite.md)中的组合部分。目标是在辅助数据的高度只能节省**固定倍数**时，仍能在一次比较中识别插入位置。以下用到 [ABC 预印本](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf) 的定理 9.1、命题 9.3、9.4、推论 10.3 和 [V 预印本](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) 的引理 5.1。本文中的同时检验与限制素数种类的步骤需另行证明。研究稿，未经同行评审或形式核验。

## 1. 设置

在 $\mathbb Q(\sqrt{-1})$ 上用几何张量泛函 $\mathsf H$，宽度 $w$ 是点集凸包周长的一半。局部线性变换不增加值，张量积对应相加，零值约定为 $-\infty$。直和的值是 $w\log\sum_i\exp(\mathsf H_i/w)$，普通和用这个表达式作上界。直和要求每一点都保留分块编号。以下称只在一个点保留编号为堆叠。堆叠可按普通和估计。两点共享的 $r$ 值指标指两点间的单位阵，简称线，值为两点距离乘 $\log r$。记 $F_v$ 为在无穷位的 Euclidean 范数和在有限位的最大项范数。所有位之和用除以绝对域次数的局部次数 $n_v$ 作权重，各有理位上方权重和为 1。

只用四点 $A,L,M,T_0$。令 $s_A=|AT_0|$，设
$$
  e=w-s_A>0,\qquad |AL|+|LM|-|AM|\le e/10.
$$
这四点、$0<\zeta<1$ 固定。取充分大的固定整数 $\mathfrak m$，令
$$
  F=\log\mathfrak m,\qquad E=e F,\qquad \epsilon=10^{-3}.
$$
接下来 $S\to\infty$，$h\asymp S^2$。为每个 $S$ 取 $R=\lceil S^8\rceil$ 个不同素数 $\ell$，$10\log S\le\log\ell\le12\log S$。给定同格式的两个目标张量 $C_1,C_2$ 和每个 $\ell$ 的辅助张量 $U_\ell$。允许 $M$ 处格式不同，其他点用公共空间。令 $\Delta=C_1-C_2$，$U$ 是在 $M$ 堆叠全部 $U_\ell$ 的结果。从 $M$ 可以读到辅助素数。每个张量都可以在 $M$ 有其他内部标记。假设下列四组性质。

**(a) 高度。** 两个目标非零，在 $T_0$ 处行支撑不交。每个 $U_\ell$ 非零。设 $a_\infty\ge0$ 为实数，$g$ 为正整数。假设
$$
 \begin{gathered}
   \log F_\infty(C_1)\le a_\infty,\qquad
   a_\infty-\log g\le-\zeta h,\qquad \log g\le 3h,\qquad
   \log^+ F_\infty(C_2)\le 3h,\\
   \sum_{v\nmid\infty}n_v\log^+\max(F_v(C_1),F_v(C_2/g))\le h\mathfrak m^{-\kappa},
   \qquad
   \sum_v n_v\log^+ F_v(U)\le h\mathfrak m^{-2}.
 \end{gathered} \tag{1}
$$
$\kappa>0$ 固定，$\mathfrak m$ 可依赖它。这里及以下 $\log^+0=0$。$\mathfrak m$ 足够大之后才要求这些式子对充分大的 $S$ 成立。

**(b) 局部模拟。** 在所选的**每个**素数处所有数据都整。对每个 $\ell$，在 $M$ 对 $U_\ell$ 作一次有理线性变换，可以模 $\ell^{b_s}$ 得到 $\Delta$，其中 $b_s\gg_{\mathfrak m} S$。不控制此变换在其他位的大小。

**(c) 单位置比较。** 有实数 $P$ 使
$$
 P-\epsilon E\le \mathsf H(U_\ell)\le\mathsf H(U)\le P+\epsilon E,\qquad
                 \mathsf H(C_1)\le P+\epsilon E. \tag{2}
$$

**(d) 检验。** 对固定的上述数据，有无穷多个证书素数 $p\equiv1\bmod 4$。在剩余域上有只用 $A,T_0$ 的局部操作 $\mathrm{Act}$，所需额外资源仅为两点间的一条线，其值至多 $Q+\epsilon E$。这里 $Q$ 可以随 $p$ 变。用 ABC 命题 9.4 的 $\mathsf H_p$，要求
$$
 \mathsf H_p(\mathrm{Act}(C_1))\ge P+Q-\epsilon E,\qquad
 \mathsf H_p\left(\mathrm{Act}\left(\mathop{\mathrm{stack}}_{\ell\in D} U_\ell\right)\right)
                  \le P+Q-100 E \quad (1\le|D|\le\mathfrak m^2).
 \tag{3}
$$
按该命题的约定，可指定任意固定有限组特征零张量供比较，选定足够的宽度与格式界，计算次数固定，各格式项数为 $p^{O(1)}$。所有剩余域比较允许加 $o_{p\to\infty}(1)$，先固定 $S$ 再取此极限。

**引理。** 对充分大的 $\mathfrak m$，这些数据不可能随 $S$ 无界地存在。

## 2. 允许的素数个数

在 $M$ 堆叠所有 $a$ 个位置的有序张量积，每处填一个 $U_\ell$，整串中不同 $\ell$ 的个数至多 $s$，所得张量记为 $U(a,s)$。空串为标量 1。用 $X(a,b,s)$ 表示下述张量。在 $a$ 个位置中选 $b$ 个放 $C_1$，其他放 $U(a-b,s)$，在 $M$ 保留所选子集和所有未选位置的素数编号。特别地 $X(a,0,s)=U(a,s)$。对所有 $s\ge1$，
$$
       a(P-\epsilon E)\le \mathsf H(U(a,s))\le a(P+\epsilon E). \tag{4}
$$
左边在 $M$ 选定一种素数，右边从 $U^{\otimes a}$ 在 $M$ 删除不允许的串。

置
$$
 B=\lceil(\log S)^2\rceil,\quad n_0=\mathfrak m B,\quad a_0=n_0-B,\quad
 \tau=\zeta/40 .
$$
固定 $0<\alpha<1/2$ 使 $2w\alpha<10^{-3}e$，再固定整数 $q_0$ 使 $(1-\tau)^{q_0}\le\alpha$。由 (4) 和单调性，可选
$$
 1\le s\le s+q_0+1\le \mathfrak m^2,\qquad
 0\le \mathsf H(U(a_0,s+q_0+1))-\mathsf H(U(a_0,s))\le\epsilon BE .
 \tag{5}
$$
事实上考察从 1 开始、步长 $q_0+1$ 的不相交增量。增量总和至多 $2\epsilon a_0 E$，个数至少 $2\mathfrak m$。令 $H_0=\mathsf H(U(a_0,s))$。要证明
$$
 \begin{split}
      \mathsf H(X(n_0,B,s))&\le H_0+BP+0.01 BE,\\
      \mathsf H(X(a_0,b,s))&\le H_0+0.01 BE\qquad (0\le b\le B).
 \end{split} \tag{6}
$$

## 3. 一次消去固定比例的目标

取 $a=n_0$ 或 $a_0$，$\alpha B<b\le B$，$s\le s'<s+q_0$，置 $r=\lceil\tau b\rceil$。先证
$$
 \mathsf H(X(a,b,s'))\le
   \max_{r\le j\le b}\mathsf H(X(a,b-j,s'+1))+
      w\log(b+1)+O_\zeta(w)+o_{S\to\infty}(1). \tag{7}
$$

**逐位分解。** 在无穷位取 $E_v=X(a,b,s')$，$Y_v=0$。在有限位，把每个已选位置的 $C_1$ 展为 $C_2+\Delta$，把含少于 $r$ 个 $\Delta$ 的项之和记为 $E_v$，其余为 $Y_v$。各串的标记保持不动。这两个分解都在数域上给出。有限位的 $E_v$ 也非零。在所选的 $b$ 个位置都投影到 $C_2$ 的行支撑，得到 $C_2^{\otimes b}$ 乘
$$
 \sum_{j=0}^{r-1}(-1)^j\binom bj=(-1)^{r-1}\binom{b-1}{r-1}\ne0
$$
再乘未选位置的张量，选定一串即可。

在有限位，每项至少有 $(1-\tau)b$ 个 $C_2$。以 (1) 中有限位最大值的正对数记为 $l_v$，有
$$
 \log F_v(E_v)\le
 (1-\tau)b\log|g|_v+b l_v+(a-b)\log^+ F_v(U).
$$
两种张量的有限位正对数均可删去第一项来估计。在无穷位，选择子集只使对数多出至多 $\frac12\log\binom ab$，因为分块正交。合计得
$$
 \sum_v n_v\log F_v(E_v)
 \le b(-\zeta+3\tau)h+(b\mathfrak m^{-\kappa}+a\mathfrak m^{-2})h+\tfrac12\log\binom ab .
$$
因 $a/b\le\mathfrak m/\alpha$，总和至多 $-\zeta bh/2$，两种张量的正对数和均小于 $10bh$。ABC 命题 9.3 取高度 $bh$，$\sigma=\zeta/2$，得到
$$
           \mathsf H(X(a,b,s'))\le\max_v\mathsf H(Y_v)+O_\zeta(w).
$$

**局部模拟。** 把有限位 $Y_v$ 中剩下的 $C_2$ 都改写为 $C_1-\Delta$。得到的每一串含有 $j\ge r$ 个 $\Delta$ 和 $b-j$ 个 $C_1$，未选位置仍用至多 $s'$ 种素数。令 $Z$ 是所有这类串的堆叠，三类位置都在 $M$ 标记。把多个系数合并、遗忘部分标记均只需在 $M$ 线性变换，所以 $\mathsf H(Y_v)\le\mathsf H(Z)$。令
$$
  U_*=\mathop{\mathrm{stack}}_{r\le j\le b} X(a,b-j,s'+1),\qquad
  Y_*=\mathop{\mathrm{stack}}(U_*,Z).
$$
给定任一模拟素数 $\ell$，可从 $U_*$ 用仅在 $M$ 的变换模 $\ell^{b_s}$ 得到 $Y_*$。保留原堆叠。在 $Z$ 要填入 $\Delta$ 的位置选 $U_\ell$，使用 (b) 的变换。其余位置至多用 $s'$ 种，所以所需的源串全部存在。同一源串可以按需复制，目的块由 $M$ 分开，故不产生倍数。

$Y_*$ 在所有这些素数处整，其 $\Lambda=\sum_v n_v\log^+ F_v(Y_*)=O_{\mathfrak m}(Bh)$。有限位用最大项和 (1)，无穷位用乘法性和正交分块，位置标记只增加 $O_{\mathfrak m}(B)$，各素数选择的代价已由 $F_\infty(U)$ 包含。由 V 引理 5.1，取全部 $\ell$ 上方的位，参数
$$
 u=\frac{\Lambda}{R b_s\min_\ell\log\ell}
   =O_{\mathfrak m}\left(\frac{B S}{S^8\log S}\right)\to0 .
$$
故 $\mathsf H(Z)\le\mathsf H(Y_*)\le\mathsf H(U_*)+o(1)$。在 $U_*$ 对 $j$ 作普通和估计，即得 (7)。这一步没有为 $\Delta$ 的位置额外支付 $\log\binom bj$。

## 4. 递推的终点

从 (6) 左边任一张量出发，反复用 (7)，不超过 $q_0$ 次就到 $b'\le\alpha B$。沿最大值对应的分支累计的附加量为 $O_{\mathfrak m,\zeta,w}(\log(B+1))=o(B)$。终点直接按子集求和，
$$
 \mathsf H(X(a,b',s''))\le
  \mathsf H(U(a-b',s''))+b'(P+\epsilon E)+w\log\binom a{b'},
 \qquad s\le s''\le s+q_0 .
$$
最后一项至多 $2w\alpha BF$，因为 $\log\binom a{b'}\le b'\log(\exp(1)a/b')$，$\mathfrak m$ 可依赖 $\alpha$。

* $a=n_0$ 时，将 $a_0$ 个辅助与其余 $B-b'$ 个分开，前者用 (5)，后者用 (2)。忽略两部分间的素数种类限制给出上界。
* $a=a_0$ 时，在 $U(a_0-b',s'')$ 之后附上 $b'$ 个同一固定素数的辅助。这可由 $U(a_0,s''+1)$ 在 $M$ 选出。因 $s''+1\le s+q_0+1$，仍可用 (5)。用 (2) 扣除 $b'(P-\epsilon E)$。

两种情形的总损失均小于 $0.01 BE$，得到 (6)。

## 5. 在剩余域中比较两组子集

在 $[n_0]$ 的 $B$ 元子集中可以取一族 $\mathcal C$，满足
$$
 |J\setminus I|\ge B/3\quad(I\ne J),\qquad
  BF/2\le\log|\mathcal C|\le 2 BF.
$$
贪心选取后删去近邻即可。原有 $\binom{n_0}B\ge\mathfrak m^B$ 个，每次删去至多 $\sum_{i\le B/3}\binom Bi\binom{n_0-B}i\le\exp(BF/3+O(B))$ 个。上界用 $\binom{n_0}B\le(\exp(1)\mathfrak m)^B$。

固定 $S$ 后用 ABC 命题 9.4，在相同的一组 $\mathsf H_p$ 上比较 (2)、(6)、$U(a_0,s)$ 及 (3) 所需的有限组特征零张量。下文省略加性 $o_{p\to\infty}(1)$。从 $X(n_0,B,s)$ 在 $M$ 限制所选子集 $I\in\mathcal C$，在 $A,T_0$ 间加共享指标 $J\in\mathcal C$，在 $J$ 中的每处应用 $\mathrm{Act}$，保留 $J$。这是合法的局部操作，因为只需 $A,T_0$ 知道 $J$，额外的 $B$ 条线可随 $J$ 在两端同步重排。记结果为 $Y$，令
$$
             Z_0=H_0+B(P+Q)+s_A\log|\mathcal C|.
$$
由 (6) 及线的代价，
$$
              \mathsf H_p(Y)\le Z_0+0.011 BE . \tag{8}
$$

把 $I=J$ 的项之和记为 $Y_d$。在 $A,M$ 已有相同编号，按 ABC 推论 10.3 复制到 $L$，代价至多 $(e/10)\log|\mathcal C|$。此时四点共享编号，各块由 $U(a_0,s)$ 与 $B$ 个 $\mathrm{Act}(C_1)$ 组成。直和规则和 (3) 给出
$$
 \mathsf H_p(Y_d)\ge Z_0+0.9e\log|\mathcal C|-\epsilon BE
                         \ge Z_0+0.449 BE. \tag{9}
$$

估计 $Y-Y_d$ 时固定 $J$，再固定 $I\cap J$，至多 $2^B$ 种。另固定原来所有辅助位置实际用过的素数集合 $D$，至多 $(R+1)^s$ 种。令 $d=|J\setminus I|\ge B/3$。每一组都可在 $M$ 从以下三者的积得到。

1. $B-d$ 个 $\mathrm{Act}(C_1)$。
2. $d$ 个 $\mathrm{Act}(\mathrm{stack}_{\ell\in D}U_\ell)$。
3. $X(a_0,d,s)$，用于 $J$ 以外的位置。

确实，从编号可以恢复 $I$、各辅助素数和全部位置，所以可在 $M$ 删除 $I\notin\mathcal C$ 的串，并要求实际用的集合恰好等于 $D$，各串只出现一次。检验没有动过 $M$。由 (2) 与线的上界，第一类每个值至多 $P+Q+2\epsilon E$。第二类用 (3)，第三类用 (6)。按普通和估计，
$$
 \begin{split}
 \mathsf H_p(Y-Y_d)
  &\le Z_0+0.012 BE-100 BE/3+
       e\log|\mathcal C|+w B\log2+w s\log(R+1)\\
  &\le Z_0-20 BE .
 \end{split} \tag{10}
$$
这里 $\mathfrak m$ 预先足够大使 $w\log2<E$，且 $s\le\mathfrak m^2$ 固定有界，$s\log(R+1)=o(B)$。最后由 $Y_d=Y-(Y-Y_d)$，(8)、(10) 与普通和规则给出的上界小于 (9)。以上在固定 $S$ 后先让 $p\to\infty$，共同的 $Z_0$ 可以逐次消去。矛盾。
