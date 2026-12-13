# Draft Email to Corresponding Authors of `arXiv:2610.07102` (DO NOT SEND AUTOMATICALLY)

- **To**: Yingbin Ma (`mayingbincw@htu.cn`)
- **Cc**: Hongci Liao (`hcliao@xhu.edu.cn`)
- **Subject**: Cyclic Hamilton cycle decompositions of carousel tournaments $T_{3q}$, $T_{5q}$, prime powers, and $T_{21}$ (with Lean 4 formalization)

---

Dear Professor Ma and Professor Liao,

I read with great interest your recent preprint *Cyclic Hamilton Cycle Decompositions of Carousel Tournaments of Order $pq$* (arXiv:2610.07102, October 2026), in which you establish existence for primes $7 \le p < q$ and note in Section 5 that the remaining semiprime cases $p \in \{3, 5\}$ remain open.

I am writing to share a complementary manuscript and machine-checked Lean 4 formalization that resolves the remaining odd semiprime cases as well as odd prime powers:

1. **Non-existence for odd prime powers and small exceptions**: $T_{p^k}$ ($p$ odd prime, $k \ge 2$), $T_{15}$, and $T_{21}$ admit no cyclic Hamilton cycle decomposition. In particular, $T_{21}$ separates directed carousel tournaments from undirected complete graphs $K_n$ (where Buratti and Del Fra proved that $K_{21}$ does admit a cyclic decomposition), shifting the minimum composite order from $21$ to $33$.
2. **Complete characterization for $T_{3q}$**: for every odd prime $q$, $T_{3q}$ admits a cyclic Hamilton cycle decomposition if and only if $q \ge 11$.
3. **Complete characterization for $T_{5q}$**: for every odd prime $q$, $T_{5q}$ admits a cyclic Hamilton cycle decomposition if and only if $q \ge 7$.
4. **Exact minimum composite order**: $n = 33$ is the smallest odd composite order admitting a cyclic Hamilton cycle decomposition.

Together with your Theorem 1.3 for $7 \le p < q$, these results complete the classification for all odd semiprimes $n = pq$: $T_{pq}$ admits a cyclic Hamilton cycle decomposition if and only if $p \neq q$ and $pq \notin \{15, 21\}$.

Our constructions for $T_{3q}$ and $T_{5q}$ use a primitive-root-free zig-zag block-orbit method, and all four self-contained theorems have been formally verified in Lean 4 (`v4.36.0` + Mathlib4) with zero `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Repository: https://github.com/HABAI182/lean4-combinatorics
- Zenodo archive DOI: `[DOI_PLACEHOLDER_AFTER_ZENODO]`

Before posting our preprint to arXiv, I wanted to check politely whether you or your collaborators already have overlapping work in progress on the $p \in \{3, 5\}$ families or the $T_{21}$ / prime-power obstructions, and to welcome any comments or suggestions you may have on how we cite and relate to your paper.

Thank you very much for your time and for introducing this very nice problem.

Best regards,

Bailian He
Zhejiang University
[YOUR_EMAIL]
