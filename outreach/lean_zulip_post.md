# Draft Post for Lean Zulip (`#announce` or `#maths`) — DO NOT POST AUTOMATICALLY

**Suggested Stream / Topic**: `#announce` (or `#maths`) → Topic: `Self-contained Lean 4 classification of cyclic Hamilton cycle decompositions of all odd semiprime carousel tournaments`

---

Hi everyone,

I'd like to share a 100% self-contained Lean 4 (`v4.36.0` + Mathlib4) formalization (7 files in namespace `AutoMath.OpenDiscovery`) resolving the existence of cyclic Hamilton cycle decompositions of **carousel tournaments** $T_n = \mathrm{Cay}(\mathbb{Z}_n, \{1, \dots, (n-1)/2\})$ for all odd prime powers and all odd semiprimes:

- **Repository**: https://github.com/HABAI182/lean4-combinatorics
- **Zenodo DOI (`v1.0.0`)**: https://doi.org/10.5281/zenodo.25159877 (concept DOI: https://doi.org/10.5281/zenodo.25159876)

### Main formalized theorems (`AutoMath.OpenDiscovery.Main`)

1. **`cyclic_ham_decomp_semiprime_iff`** (100% self-contained, zero external dependencies):
   ```lean
   theorem cyclic_ham_decomp_semiprime_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
       (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
       (∃ F, IsCyclicHamDecomp (p * q) F) ↔ p ≠ q ∧ p * q ≠ 15 ∧ p * q ≠ 21
   ```
   (Combining `target_proof` for $T_{p^k}$, `no_cyclic_ham_decomp_15`, `no_cyclic_ham_decomp_21`, `exists_cyclic_ham_decomp_three_mul` for $T_{3q}$, `exists_cyclic_ham_decomp_five_mul` for $T_{5q}$, and `exists_cyclic_ham_decomp_prime_mul`—a short, primitive-root-free double zig-zag construction for all primes $7 \le p < q$.)
2. **`min_composite_order_33`** (paired with `exists_cyclic_ham_decomp_33`): Every odd composite $n \ge 3$ admitting a cyclic Hamilton cycle decomposition satisfies $33 \le n$, establishing $n = 33$ as the exact minimum composite order. (Notably, $T_{21}$ diverges from undirected $K_{21}$, which Buratti & Del Fra 2004 showed *does* admit a cyclic decomposition.)

### Verification & Methodology

- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- All 11 top-level theorems in `AutoMath.OpenDiscovery.Main` depend strictly on `[propext, Classical.choice, Quot.sound]` (full audit log in `AUDIT.md`).
- Exploratory block-orbit pattern discovery and Lean drafting used LLM-assisted workflows (Claude & Gemini); the companion manuscript (`paper/main.tex`) presents clean, hand-verifiable proofs matching the Lean definitions 1-to-1.

### Polite request regarding arXiv endorsement

I am preparing to submit the companion manuscript (`paper/main.tex`) to `math.CO` (with cross-list to `cs.LO`). As a first-time submitter to `math.CO`, if anyone here is an active arXiv endorser in `math.CO` (or `cs.LO`) and has a few minutes to glance over the manuscript and Lean formalization, I would be very grateful for any feedback or consideration for endorsement.

Thanks!
Bailian He (Zhejiang University, `hebailian@zju.edu.cn`)
