# Draft Post for Lean Zulip (`#announce` or `#maths`) — DO NOT POST AUTOMATICALLY

**Suggested Stream / Topic**: `#announce` (or `#maths`) → Topic: `Cyclic Hamilton cycle decompositions of carousel tournaments (T_{p^k}, T_{15}, T_{21}, T_{3q}, T_{5q})`

---

Hi everyone,

I'd like to share a self-contained Lean 4 (`v4.36.0` + Mathlib4) formalization (~1,958 lines across 6 files, namespace `AutoMath.OpenDiscovery`) resolving the existence of cyclic Hamilton cycle decompositions of composite **carousel tournaments** $T_n = \mathrm{Cay}(\mathbb{Z}_n, \{1, \dots, (n-1)/2\})$ for all odd prime powers, $T_{15}, T_{21}$, and the infinite semiprime families $T_{3q}$ and $T_{5q}$:

- **Repository**: https://github.com/HABAI182/lean4-combinatorics
- **Zenodo DOI**: `[DOI_PLACEHOLDER_AFTER_ZENODO]`

### Main formalized theorems (`AutoMath.OpenDiscovery.Main`)

1. **`target_proof`** (`Solution.lean`): $T_{p^k}$ has no cyclic Hamilton cycle decomposition for any odd prime $p$ and $k \ge 2$.
2. **`no_cyclic_ham_decomp_15`**, **`no_cyclic_ham_decomp_21`** (`Sporadic.lean`): Neither $T_{15}$ nor $T_{21}$ admits a cyclic Hamilton cycle decomposition. (Interestingly, this diverges from undirected $K_n$, where Buratti & Del Fra 2004 showed $K_{21}$ *does* admit one.)
3. **`cyclic_ham_decomp_three_mul_iff`** (`Main.lean`): For every odd prime $q$, `(∃ F, IsCyclicHamDecomp (3 * q) F) ↔ 11 ≤ q`.
4. **`cyclic_ham_decomp_five_mul_iff`** (`Main.lean`): For every odd prime $q$, `(∃ F, IsCyclicHamDecomp (5 * q) F) ↔ 7 ≤ q`.
5. **`min_composite_order_33`** (`Main.lean`, paired with `exists_cyclic_ham_decomp_33`): Every odd composite $n \ge 3$ with a cyclic Hamilton cycle decomposition satisfies $33 \le n$, establishing $n = 33$ as the exact minimum composite order.

Combined with Theorem 1.3 of Liao, Peng, Li, and Ma (`arXiv:2610.07102`, Oct 2026) for primes $7 \le p < q$, this completes the classification for all odd semiprimes $n = pq$: $T_{pq}$ admits a cyclic Hamilton cycle decomposition iff $p \neq q$ and $pq \notin \{15, 21\}$.

### Verification & Methodology

- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- All 9 top-level theorems (`hypotheses_nonvacuous`, `target_proof`, `no_cyclic_ham_decomp_15`, `no_cyclic_ham_decomp_21`, `exists_cyclic_ham_decomp_three_mul`, `exists_cyclic_ham_decomp_five_mul`, `cyclic_ham_decomp_three_mul_iff`, `cyclic_ham_decomp_five_mul_iff`, `min_composite_order_33`) depend strictly on `[propext, Classical.choice, Quot.sound]` (full audit log in `AUDIT.md`).
- Exploratory block-orbit search and Lean drafting used LLM-assisted workflows (Claude & Gemini); the companion manuscript (`paper/main.tex`) rewrites all proofs into short, hand-verifiable combinatorics arguments matching the Lean definitions 1-to-1.

### Polite request regarding arXiv endorsement

I am preparing to submit the companion manuscript (`paper/main.tex`) to `math.CO` (with possible cross-list to `cs.LO`). As a first-time submitter to `math.CO`, if anyone here is an active arXiv endorser in `math.CO` (or `cs.LO`) and has a few minutes to glance over the manuscript and Lean formalization, I would be very grateful for feedback or consideration for endorsement.

Thanks!
Bailian He (Zhejiang University)
