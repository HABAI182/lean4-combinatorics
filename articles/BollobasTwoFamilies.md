# A Lean 4 Formalization of Bollobás's Two Families Theorem

## Abstract

We present a complete, self-contained formalization in Lean 4 (Mathlib4) of Bollobás's Two Families Theorem (1965) in its general weighted (LYM-type) form, together with its classical uniform corollary. The proof proceeds by strong induction on the cardinality of the ground set via element deletion and double counting, avoiding permutations or probability spaces entirely.

## 1. Main Theorem

**Theorem (Bollobás, 1965).** Let $\{(A_i, B_i)\}_{i \in s}$ be a finite family of pairs of finite sets satisfying:
1. $A_i \cap B_i = \emptyset$ for all $i \in s$;
2. $A_i \cap B_j \neq \emptyset$ for all distinct $i, j \in s$.

Then
$$\sum_{i \in s} \frac{1}{\binom{|A_i| + |B_i|}{|A_i|}} \le 1.$$

**Corollary (Uniform Bound).** Under the same hypotheses, if $|A_i| \le a$ and $|B_i| \le b$ for all $i \in s$, then
$$|s| \le \binom{a + b}{a}.$$

Equality is attained, for example, by taking all $\binom{a+b}{a}$ pairs $(A, [a+b] \setminus A)$ with $|A| = a$ (in the smallest non-trivial case $a = b = 1$, $A_0 = \{0\}, B_0 = \{1\}$ and $A_1 = \{1\}, B_1 = \{0\}$ give $\frac{1}{2} + \frac{1}{2} = 1$).

## 2. Proof Outline

Let $U = \bigcup_{i \in s} (A_i \cup B_i)$ and proceed by strong induction on $N = |U|$.

- **Base case ($|s| \le 1$).** If $s = \emptyset$, the sum is $0 \le 1$. If $s = \{i_0\}$, then $\binom{|A_{i_0}| + |B_{i_0}|}{|A_{i_0}|} \ge 1$, so the single term is at most $1$.
- **Inductive step ($|s| \ge 2$).** For every $i \in s$, pick $j \in s \setminus \{i\}$; since $A_j \cap B_i \neq \emptyset$, we have $|B_i| \ge 1$, and in particular $N = |U| \ge 1$.

For each $x \in U$, define the restricted index set
$$s_x = \{i \in s : x \notin A_i\}, \qquad A'_x(i) = A_i, \qquad B'_x(i) = B_i \setminus \{x\}.$$

**Lemma 1 (Preservation of Hypotheses).** For every $x \in U$, the family $\{(A'_x(i), B'_x(i))\}_{i \in s_x}$ lives inside $U \setminus \{x\}$ (of size $N - 1 < N$) and satisfies both hypotheses:
- $A_i \cap (B_i \setminus \{x\}) = \emptyset$ because $A_i \cap B_i = \emptyset$;
- For distinct $i, j \in s_x$, there exists $y \in A_i \cap B_j$; since $x \notin A_i$, we have $y \neq x$, hence $y \in A_i \cap (B_j \setminus \{x\})$.

By the induction hypothesis, for every $x \in U$,
$$\sum_{i \in s_x} \frac{1}{\binom{|A_i| + |B_i \setminus \{x\}|}{|A_i|}} \le 1.$$

**Lemma 2 (Binomial Absorption Identity).** For integers $a \ge 0$, $b \ge 1$, and $N \ge a + b$,
$$\binom{a+b}{a} b = (a+b)\binom{a+b-1}{a},$$
and consequently
$$\frac{b}{\binom{a+b-1}{a}} + \frac{N - a - b}{\binom{a+b}{a}} = \frac{N}{\binom{a+b}{a}}.$$

Summing the inductive inequality over all $x \in U$ and exchanging the order of summation gives
$$\sum_{i \in s} \sum_{x \in U \setminus A_i} \frac{1}{\binom{|A_i| + |B_i \setminus \{x\}|}{|A_i|}} \le N.$$

For each fixed $i \in s$, partition $U \setminus A_i$ into $B_i$ (of size $b_i = |B_i| \ge 1$, where $|B_i \setminus \{x\}| = b_i - 1$) and $(U \setminus A_i) \setminus B_i$ (of size $N - a_i - b_i$, where $|B_i \setminus \{x\}| = b_i$). Applying Lemma 2 to each $i \in s$ yields
$$N \sum_{i \in s} \frac{1}{\binom{|A_i| + |B_i|}{|A_i|}} \le N.$$
Dividing by $N > 0$ proves the main theorem. The uniform corollary follows immediately from the monotonicity $\binom{a' + b'}{a'} \le \binom{a + b}{a}$ for $a' \le a$ and $b' \le b$.

## 3. Source Code

- Specification: [Statement.lean](../AutoMath/BollobasTwoFamilies/Statement.lean)
- Formal Proof: [Solution.lean](../AutoMath/BollobasTwoFamilies/Solution.lean)

## 4. Formal Verification

Both the weighted theorem and its uniform corollary have been formally verified in Lean 4 (v4.36.0) with Mathlib4, compiling with zero `sorry` placeholders and depending exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Non-vacuity of the hypotheses is formally witnessed on the tight equality case $A_0 = \{0\}, B_0 = \{1\}$ and $A_1 = \{1\}, B_1 = \{0\}$.

## References

- B. Bollobás, *On generalized graphs*, Acta Mathematica Academiae Scientiarum Hungaricae **16** (3–4), 1965, pp. 447–452. [doi:10.1007/BF01904851](https://doi.org/10.1007/BF01904851)
