# Carousel 竞赛图的循环哈密顿圈分解：素数幂、零星例外及 $T_{3q}, T_{5q}$ 边界无穷族

## 摘要

对奇数 $n \ge 3$，*Carousel 竞赛图* $T_n$ 定义为 $\mathbb{Z}/n\mathbb{Z}$ 上以 $\{1, 2, \dots, (n-1)/2\}$ 为连接集的正则 Cayley 竞赛图。围绕 Kelly 猜想的对称性推广及 Liao 等人近期工作（arXiv:2610.07102，证明了素数 $7 \le p < q$ 时 $T_{pq}$ 存在循环哈密顿圈分解），本文完整解决了全部剩余的半素数与素数幂边界情形：

1. **素数幂不可能定理**：对任意奇素数 $p$ 与整数 $k \ge 2$，$T_{p^k}$ **不存在**循环哈密顿圈分解。
2. **非素数幂零星例外**：$T_{15}$ 与 $T_{21}$ 均**不存在**循环哈密顿圈分解。
3. **$p = 3$ 与 $p = 5$ 构造性无穷族**：对任意素数 $q \ge 11$，$T_{3q}$ **存在**循环哈密顿圈分解；对任意素数 $q \ge 7$，$T_{5q}$ **存在**循环哈密顿圈分解。

结合 Liao 等人（2026）的结果，本文完成了所有半素数阶 $n = pq$（$p, q$ 为奇素数）的完全分类：$T_{pq}$ 存在循环哈密顿圈分解当且仅当 $p \neq q$ 且 $\{p, q\} \notin \{\{3, 5\}, \{3, 7\}\}$。此外，$n = 33$ 是存在此类分解的最小合数阶。全部主定理均已在 Lean 4（Mathlib4）中完成完整形式化验证。

## 1. 定义与主定理

设 $n \ge 3$ 为奇数。在 Carousel 竞赛图 $T_n$ 中，顶点集为 $\mathbb{Z}/n\mathbb{Z}$，从 $x$ 到 $y$ 有有向弧当且仅当 $(y - x) \bmod n \in \{1, 2, \dots, (n-1)/2\}$。一条*哈密顿圈*对应于一个满周期 $n$-轮换 $\sigma \in S(\mathbb{Z}/n\mathbb{Z})$，满足对任意 $x$ 均有弧 $x \to \sigma(x)$。若哈密顿圈族 $F$ 恰好将 $T_n$ 的全部弧做不交划分，且在平移 $\tau(x) = x + 1$ 的共轭作用下封闭：
$$\mathrm{tr}(\sigma) := \tau \circ \sigma \circ \tau^{-1} \in F \quad (\forall \sigma \in F),$$
则称 $F$ 为 $T_n$ 的一个*循环哈密顿圈分解*。

**定理 1（素数幂不可能定理）。** 对任意奇素数 $p$ 与任意 $k \ge 2$，$T_{p^k}$ 不存在循环哈密顿圈分解。

**定理 2（零星例外不可能定理）。** $T_{15}$ 与 $T_{21}$ 均不存在循环哈密顿圈分解。

**定理 3（$p = 3$ 与 $p = 5$ 边界无穷族）。**
- 对任意素数 $q \ge 11$，$T_{3q}$ 存在循环哈密顿圈分解；
- 对任意素数 $q \ge 7$，$T_{5q}$ 存在循环哈密顿圈分解。

**推论（半素数阶完全分类与 $n = 33$ 的最小性）。**
1. 对任意奇素数 $q$，$T_{3q}$ 存在循环哈密顿圈分解当且仅当 $q \ge 11$；
2. 结合 Liao 等人（arXiv:2610.07102，覆盖 $7 \le p < q$），对任意奇素数 $p, q$，$T_{pq}$ 存在循环哈密顿圈分解当且仅当 $p \neq q$ 且 $\{p, q\} \notin \{\{3, 5\}, \{3, 7\}\}$；
3. $n = 33$ 是存在循环哈密顿圈分解的最小奇合数（更小的奇合数 $9, 15, 21, 25, 27$ 均已由定理 1–2 排除）。

## 2. 证明思路

### 2.1 素数幂阻碍（定理 1）
令 $n = p^k$（$p$ 为奇素数，$k \ge 2$），取 $a = p^{k-1}$。由 $p \ge 3$ 知 $1 \le a \le (p^k - 1)/2$，故 $0 \to a$ 是 $T_{p^k}$ 的一条弧。设 $\sigma \in F$ 为包含该弧的唯一哈密顿圈，$d$ 为 $\sigma$ 在平移共轭 $\mathrm{tr}$ 下的最小周期。显然 $d \mid p^k$；又因 $d$ 个互异共轭 $\mathrm{tr}^j(\sigma)\ (0 \le j < d)$ 均属于 $F$，它们从 $0$ 出发的弧互不相同，故 $d \le (p^k - 1)/2 < p^k$。作为 $p^k$ 的真因子，必有 $d \mid a = p^{k-1}$，从而 $\sigma$ 与平移 $+a$ 交换：$\sigma(x - a) + a = \sigma(x)$。归纳得 $\sigma^j(0) = ja$，于是 $\sigma^p(0) = pa \equiv 0 \pmod{p^k}$。因 $\sigma$ 是单个 $p^k$-轮换，故 $p^k \mid p$，与 $k \ge 2$ 矛盾。

### 2.2 零星例外 $T_{15}$ 与 $T_{21}$（定理 2）
- **$n = 15$**：设 $\sigma \in F$ 包含弧 $0 \to 5$，其周期 $d \mid 15$ 且 $d \le 7$，故 $d \in \{1, 3, 5\}$。若 $d \in \{1, 5\}$，则 $\sigma$ 与 $+5$ 交换，推得 $\sigma^3(0) = 0$，矛盾；若 $d = 3$，三条互异弧长 $(5, s_1, s_2) \in \{1,\dots,7\}^3$ 需在 $\mathbb{Z}/3\mathbb{Z}$ 上诱导出 $3$-轮换，迫使 $s_1 \equiv s_2 \equiv 2 \pmod 3$，但在 $\{1,\dots,7\}$ 中模 $3$ 余 $2$ 的数仅有 $2$ 和 $5$，与互异性矛盾。
- **$n = 21$**：含弧 $0 \to 7$ 的圈周期必为 $3$，经模 $3$ 条件检验，其余两条弧长只可能为 $\{1, 4\}$（和 $5$）或 $\{1, 10\}$（和 $11$）。同时含弧 $0 \to 3$ 的圈周期必为 $7$，因其在 $\mathbb{Z}/7\mathbb{Z}$ 上诱导出置换，其 $7$ 条弧长之和必为 $0 \pmod 7$。两轨道周期不同故互不相交，其 $3 + 7 = 10$ 条弧恰好铺满 $\{1, \dots, 10\}$（总和 $55 \equiv 6 \pmod 7$），从而迫使 $s_1 + s_2 \equiv 6 \pmod 7$，与 $5, 11 \not\equiv 6 \pmod 7$ 矛盾。

### 2.3 块轨道提升与无穷族构造 $T_{3q}, T_{5q}$（定理 3）
我们先证明通用的**块轨道提升引理**：若 $d \mid n$，且单射 $\mathrm{step} : \mathbb{Z}/d\mathbb{Z} \to [1, (n-1)/2]$ 使得 $r \mapsto r + \mathrm{step}(r)$ 在 $\mathbb{Z}/d\mathbb{Z}$ 上构成单个 $d$-轮换，同时总步长 $S = \sum_r \mathrm{step}(r)$ 满足 $\gcd(S, n) = d$，则 $\sigma(x) = x + \mathrm{step}(x \bmod d)$ 是 $T_n$ 的哈密顿圈，其平移轨道恰好覆盖弧长集合 $\{\mathrm{step}(r)\}$。只要若干互不相交的块覆盖了 $[1, (n-1)/2]$ 中全部非单位弧长，其余与 $n$ 互素的弧长各自构成 $1$-周期圈，即可拼成完整分解。

- **$n = 3q$（$q = 2k+1 \ge 11$ 为素数）**：构造 1 个大小为 $q$ 的大块覆盖全部 $3$ 的倍数弧长（在模 $q$ 坐标 $3x$ 下采用双向折线构造；当 $3 \mid S$ 时翻转单个代表元使总和偏移 $q$ 即可破坏整除性），以及 1 个大小为 $3$ 的小块 $\{q,\, q \bmod 3,\, (q \bmod 3) + 3\}$。
- **$n = 5q$（$q = 2k+1 \ge 7$ 为素数）**：大块沿用坐标 $5x \bmod q$ 下的折线构造（在 $k-2$ 与 $3k-1$ 间二选一使总和偏移 $q$，保证 $5 \nmid (S/q)$），并配 1 个互不相交的大小为 $5$ 的小块 $\{3k+4, q, q+10, 2q-5, 2q\}$（总和 $15(k+1)$，满足 $\gcd(15(k+1), 5q) = 5$）。

## 3. 源码链接

- 形式化定义：[Statement.lean](../AutoMath/OpenDiscovery/Statement.lean)
- 素数幂不可能定理：[Solution.lean](../AutoMath/OpenDiscovery/Solution.lean)
- 零星例外（$T_{15}, T_{21}$）：[Sporadic.lean](../AutoMath/OpenDiscovery/Sporadic.lean)
- 块轨道引理与 $T_{3q}\ (q \ge 11), T_{33}, T_{35}$：[Constructive.lean](../AutoMath/OpenDiscovery/Constructive.lean)
- $T_{5q}\ (q \ge 7)$ 无穷族：[Constructive5.lean](../AutoMath/OpenDiscovery/Constructive5.lean)

## 4. 形式化验证

上述全部定理均已在 Lean 4（v4.36.0）与 Mathlib4 下完成完整形式化验证，编译零 `sorry`，仅依赖 Lean 三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）。前提的非空真性（$p = 3, k = 2$）与循环哈密顿圈分解定义的可满足性（$T_3$ 上的 $\{x \mapsto x + 1\}$）亦均已完成形式化见证。

## 参考文献

- H. C. Liao et al., *Cyclic Hamilton Cycle Decompositions of Carousel Tournaments of Order $pq$*, arXiv:2610.07102 [math.CO], October 2026. https://arxiv.org/abs/2610.07102
