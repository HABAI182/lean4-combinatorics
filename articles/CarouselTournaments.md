# Cyclic Hamilton Cycle Decompositions of Carousel Tournaments: Prime Powers, Sporadic Exceptions, and the Boundary Families $T_{3q}$ and $T_{5q}$

## Abstract

For odd $n \ge 3$, the *carousel tournament* $T_n$ is the regular Cayley tournament on $\mathbb{Z}/n\mathbb{Z}$ with connection set $\{1, 2, \dots, (n-1)/2\}$. Motivated by symmetry-preserving versions of Kelly's conjecture and the recent theorem of Liao et al. (arXiv:2610.07102) establishing cyclic Hamilton cycle decompositions of $T_{pq}$ for primes $7 \le p < q$, we resolve all remaining semiprime and prime-power boundary cases:

1. **Prime-Power Obstruction.** For every odd prime $p$ and every integer $k \ge 2$, $T_{p^k}$ admits **no** cyclic Hamilton cycle decomposition.
2. **Sporadic Non-Prime-Power Obstructions.** Neither $T_{15}$ nor $T_{21}$ admits a cyclic Hamilton cycle decomposition.
3. **Constructive Infinite Families ($p = 3$ and $p = 5$).** For every prime $q \ge 11$, $T_{3q}$ admits a cyclic Hamilton cycle decomposition; for every prime $q \ge 7$, $T_{5q}$ admits a cyclic Hamilton cycle decomposition.

Combining these results with Liao et al. (2026) yields a complete classification for all semiprime orders $n = pq$ ($p, q$ odd primes): $T_{pq}$ admits a cyclic Hamilton cycle decomposition if and only if $p \neq q$ and $\{p, q\} \notin \{\{3, 5\}, \{3, 7\}\}$. Moreover, $n = 33$ is the smallest composite order admitting such a decomposition. All main theorems have been formally verified in Lean 4 (Mathlib4).

## 1. Definitions and Main Theorems

Let $n \ge 3$ be odd. In the carousel tournament $T_n$, there is an arc $x \to y$ on $\mathbb{Z}/n\mathbb{Z}$ whenever $(y - x) \bmod n \in \{1, 2, \dots, (n-1)/2\}$. A *Hamilton cycle* is a permutation $\sigma \in S(\mathbb{Z}/n\mathbb{Z})$ forming a single $n$-cycle with $x \to \sigma(x)$ for every $x$. A *cyclic Hamilton cycle decomposition* of $T_n$ is a family $F$ of Hamilton cycles partitioning the arc set of $T_n$ and closed under conjugation by the translation $\tau(x) = x + 1$:
$$\mathrm{tr}(\sigma) := \tau \circ \sigma \circ \tau^{-1} \in F \quad \text{for all } \sigma \in F.$$

**Theorem 1 (Prime-Power Impossibility).** For every odd prime $p$ and every $k \ge 2$, $T_{p^k}$ has no cyclic Hamilton cycle decomposition.

**Theorem 2 (Sporadic Impossibility).** Neither $T_{15}$ nor $T_{21}$ has a cyclic Hamilton cycle decomposition.

**Theorem 3 (Boundary Families $p = 3$ and $p = 5$).**
- For every prime $q \ge 11$, $T_{3q}$ has a cyclic Hamilton cycle decomposition.
- For every prime $q \ge 7$, $T_{5q}$ has a cyclic Hamilton cycle decomposition.

**Corollary (Complete Semiprime Classification & Minimality of $33$).**
1. For every odd prime $q$, $T_{3q}$ admits a cyclic Hamilton cycle decomposition if and only if $q \ge 11$.
2. Together with Liao et al. (arXiv:2610.07102, covering $7 \le p < q$), for odd primes $p, q$, $T_{pq}$ admits a cyclic Hamilton cycle decomposition if and only if $p \neq q$ and $\{p, q\} \notin \{\{3,5\}, \{3,7\}\}$.
3. The smallest composite odd integer $n$ for which $T_n$ admits a cyclic Hamilton cycle decomposition is $n = 33$ (as all smaller odd composites $9, 15, 21, 25, 27$ are ruled out by Theorems 1–2).

## 2. Proof Ideas

### 2.1 Prime-Power Obstruction (Theorem 1)
Let $n = p^k$ ($p$ odd prime, $k \ge 2$) and $a = p^{k-1}$. Since $p \ge 3$, $1 \le a \le (p^k - 1)/2$, so $0 \to a$ is an arc of $T_{p^k}$. Let $\sigma \in F$ be the unique cycle containing $0 \to a$, and let $d$ be the minimal period of $\sigma$ under translation conjugation $\mathrm{tr}$. Clearly $d \mid p^k$. Because the $d$ distinct translates $\mathrm{tr}^j(\sigma)$ ($0 \le j < d$) all belong to $F$, they leave $0$ along $d$ distinct outgoing arcs of $T_{p^k}$, forcing $d \le (p^k - 1)/2 < p^k$. As a proper divisor of $p^k$, $d$ divides $a = p^{k-1}$. Thus $\mathrm{tr}^a(\sigma) = \sigma$, i.e., $\sigma(x - a) + a = \sigma(x)$ for all $x$. By induction, $\sigma^j(0) = ja$, so $\sigma^p(0) = pa \equiv 0 \pmod{p^k}$. Since $\sigma$ is a single $p^k$-cycle, this forces $p^k \mid p$, contradicting $k \ge 2$.

### 2.2 Sporadic Obstructions $T_{15}$ and $T_{21}$ (Theorem 2)
- **Case $n = 15$.** Let $\sigma \in F$ contain the arc $0 \to 5$. Its translation period $d \mid 15$ satisfies $d \le 7$, so $d \in \{1, 3, 5\}$. If $d \in \{1, 5\}$, then $\sigma$ commutes with $+5$, giving $\sigma^3(0) = 0$, impossible for a $15$-cycle. If $d = 3$, the three distinct arc lengths $(5, s_1, s_2)$ in $\{1,\dots,7\}$ must induce a $3$-cycle on $\mathbb{Z}/3\mathbb{Z}$, forcing $s_1 \equiv s_2 \equiv 2 \pmod 3$; however only $2$ and $5$ lie in $\{1,\dots,7\}$ with residue $2 \pmod 3$, contradicting distinctness.
- **Case $n = 21$.** The cycle containing $0 \to 7$ must have period $3$ (period $1$ or $7$ yields $\sigma^3(0)=0$); checking the residue condition on $\{1,\dots,10\}$ leaves only $\{7, 1, 4\}$ or $\{7, 1, 10\}$ (non-$7$ sums $5$ and $11$). Meanwhile, the cycle containing $0 \to 3$ must have period $7$; because it induces a permutation on $\mathbb{Z}/7\mathbb{Z}$, its $7$ arc lengths sum to $0 \pmod 7$. Since the two orbits have distinct periods $3$ and $7$, their $3 + 7 = 10$ arcs partition $\{1, \dots, 10\}$ (total sum $55 \equiv 6 \pmod 7$), forcing $s_1 + s_2 \equiv 6 \pmod 7$, which neither $5$ nor $11$ satisfies.

### 2.3 Block-Orbit Lifting and Infinite Families $T_{3q}, T_{5q}$ (Theorem 3)
We establish a general **Block-Orbit Lifting Lemma**: if $d \mid n$ and an injective map $\mathrm{step} : \mathbb{Z}/d\mathbb{Z} \to [1, (n-1)/2]$ induces a single $d$-cycle $r \mapsto r + \mathrm{step}(r)$ on $\mathbb{Z}/d\mathbb{Z}$ with total step $S = \sum_r \mathrm{step}(r)$ satisfying $\gcd(S, n) = d$, then $\sigma(x) = x + \mathrm{step}(x \bmod d)$ is a Hamilton cycle of $T_n$ whose translation orbit covers precisely the arc lengths $\{\mathrm{step}(r)\}$. Any pairwise disjoint collection of blocks covering all non-unit arc lengths in $[1, (n-1)/2]$ extends to a full cyclic Hamilton cycle decomposition by taking each remaining unit arc length as a $1$-periodic cycle.

- **For $n = 3q$ ($q = 2k+1 \ge 11$ prime):** We construct one block of size $q$ covering all multiples of $3$ (via a zigzag walk in coordinates $3x \bmod q$, with a single representative flip shifting the total sum by $q$ whenever $3 \mid S$) and one block of size $3$ with arc lengths $\{q,\, q \bmod 3,\, (q \bmod 3) + 3\}$.
- **For $n = 5q$ ($q = 2k+1 \ge 7$ prime):** We construct one block of size $q$ using the same zigzag walk in coordinates $5x \bmod q$ (with a single choice between $k-2$ and $3k-1$, differing by $q$, ensuring $5 \nmid (S/q)$) and one disjoint block of size $5$ with arc lengths $\{3k+4, q, q+10, 2q-5, 2q\}$ (total sum $15(k+1)$, $\gcd(15(k+1), 5q) = 5$).

## 3. Source Code

- Specification: [Statement.lean](../AutoMath/OpenDiscovery/Statement.lean)
- Prime-Power Impossibility: [Solution.lean](../AutoMath/OpenDiscovery/Solution.lean)
- Sporadic Impossibilities ($T_{15}, T_{21}$): [Sporadic.lean](../AutoMath/OpenDiscovery/Sporadic.lean)
- Block-Orbit Lemma & $T_{3q}$ ($q \ge 11$), $T_{33}, T_{35}$: [Constructive.lean](../AutoMath/OpenDiscovery/Constructive.lean)
- $T_{5q}$ ($q \ge 7$) Family: [Constructive5.lean](../AutoMath/OpenDiscovery/Constructive5.lean)

## 4. Formal Verification

All theorems above have been formally verified in Lean 4 (v4.36.0) with Mathlib4, compiling with zero `sorry` placeholders and depending exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Non-vacuity of both the hypotheses (at $p = 3, k = 2$) and the definition of a cyclic Hamilton cycle decomposition (witnessed on $T_3$ by $\{x \mapsto x + 1\}$) is formally verified.

## References

- H. C. Liao et al., *Cyclic Hamilton Cycle Decompositions of Carousel Tournaments of Order $pq$*, arXiv:2610.07102 [math.CO], October 2026. https://arxiv.org/abs/2610.07102
