# A Lean 4 Formalization of Ore's Theorem (1960) and Dirac's Theorem (1952)

## Abstract

We present a complete, self-contained formalization in Lean 4 (Mathlib4) of **Ore's Theorem (1960)** on Hamiltonian cycles in finite simple graphs, together with **Dirac's Theorem (1952)** as an immediate corollary. The proof uses strong induction on the number of non-edges combined with the classical path-reversal ("Ore twist") and pigeonhole principle over cyclic vertex orderings `Fin n → V`.

## 1. Main Theorems

**Theorem 1 (Ore, 1960).** Let $G$ be a simple graph on a finite vertex set $V$ with $n = |V| \ge 3$. Suppose that for every pair of distinct non-adjacent vertices $u, v \in V$,
$$\deg_G(u) + \deg_G(v) \ge n.$$
Then $G$ is Hamiltonian (contains a spanning cycle visiting every vertex exactly once).

**Corollary (Dirac, 1952).** Let $G$ be a simple graph on a finite vertex set $V$ with $n = |V| \ge 3$. If every vertex $v \in V$ satisfies $2\deg_G(v) \ge n$, then $G$ is Hamiltonian.

Non-vacuity is illustrated on the 4-cycle $C_4$ ($n = 4 \ge 3$), which is non-complete ($0 \not\sim 2$) and has degree sum $2 + 2 = 4 \ge 4$ for every non-adjacent pair.

## 2. Proof Outline

We proceed by strong induction on the number of missing edges $m = \binom{n}{2} - |E(G)|$.

- **Base case ($G = K_n$).** Every complete graph on $n \ge 3$ vertices is Hamiltonian.
- **Inductive step ($G \neq K_n$).** Pick distinct non-adjacent vertices $u, v \in V$, and form $G' = G + uv$ by adding the single edge $\{u, v\}$. Clearly $G \le G'$, so $G'$ has strictly fewer missing edges ($m - 1 < m$) and inherits Ore's degree-sum condition (degrees can only increase). By the induction hypothesis, $G'$ is Hamiltonian, yielding a cyclic bijection $f : \mathrm{Fin}\, n \to V$ such that $f(i) \sim_{G'} f(i+1)$ for all $i \in \mathrm{Fin}\, n$.

If none of the cycle edges uses $\{u, v\}$, then $f$ is already a Hamiltonian cycle in $G$. Otherwise, rotating $f$ so that the missing edge $\{u, v\}$ bridges $f'(n-1)$ and $f'(0)$ produces a Hamiltonian path
$$f'(0), f'(1), \dots, f'(n-1)$$
in $G$ whose endpoints satisfy $f'(0) \not\sim_G f'(n-1)$ and $\deg_G(f'(0)) + \deg_G(f'(n-1)) \ge n$.

**Lemma (Ore Twist via Pigeonhole).** Define two subsets of $\mathrm{Fin}(n - 1)$:
$$A = \{i \in \mathrm{Fin}(n-1) : f'(0) \sim_G f'(i+1)\}, \qquad B = \{i \in \mathrm{Fin}(n-1) : f'(i) \sim_G f'(n-1)\}.$$
Since $f'$ is bijective and $G$ is loopless, $|A| = \deg_G(f'(0))$ and $|B| = \deg_G(f'(n-1))$. Because $|A \cup B| \le n - 1 < n \le |A| + |B|$, the intersection $A \cap B$ is nonempty. Choose $k \in A \cap B$, so that $f'(0) \sim_G f'(k+1)$ and $f'(k) \sim_G f'(n-1)$. Reversing the suffix $[k+1, n-1]$ defines a new bijection $g : \mathrm{Fin}\, n \to V$:
$$g(j) = \begin{cases} f'(j), & j \le k, \\ f'(n + k - j), & j > k, \end{cases}$$
which satisfies $g(j) \sim_G g(j+1)$ for every $j \in \mathrm{Fin}\, n$, giving a Hamiltonian cycle in $G$.

Dirac's Theorem follows immediately: if $2\deg_G(v) \ge n$ for all $v$, then $\deg_G(u) + \deg_G(v) \ge n$ for every pair $u, v$.

## 3. Source Code

- Specification: [Statement.lean](../AutoMath/OreDirac/Statement.lean)
- Formal Proof: [Solution.lean](../AutoMath/OreDirac/Solution.lean)

## 4. Formal Verification

Both Ore's Theorem and Dirac's Theorem have been formally verified in Lean 4 (v4.36.0) with Mathlib4, compiling with zero `sorry` placeholders and depending exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Non-vacuity of the hypotheses is formally witnessed on the non-complete 4-cycle $C_4$.

## References

- G. A. Dirac, *Some theorems on abstract graphs*, Proceedings of the London Mathematical Society, Series 3, **2** (1), 1952, pp. 69–81. [doi:10.1112/plms/s3-2.1.69](https://doi.org/10.1112/plms/s3-2.1.69)
- Ø. Ore, *Note on Hamilton circuits*, The American Mathematical Monthly **67** (1), 1960, p. 55. [doi:10.2307/2308928](https://doi.org/10.2307/2308928)
