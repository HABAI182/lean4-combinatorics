import AutoMath.OpenDiscovery.AllOdd.Dispatch
import AutoMath.OpenDiscovery.AllOdd.Seeds3
import AutoMath.OpenDiscovery.AllOdd.NineBase
import AutoMath.OpenDiscovery.AllOdd.HolesClose

/-!
# Carousel tournaments of odd order: complete unconditional classification

For every odd `n ≥ 3`, the carousel tournament `T_n` admits a cyclic Hamilton cycle decomposition
if and only if `n` is not a proper prime power (`p ^ k` with `p` prime and `k ≥ 2`) and
`n ∉ {15, 21}`. In particular, every odd prime `p = p ^ 1` admits a cyclic Hamilton decomposition.

* **Necessity** (`cyclic_ham_decomp_odd_imp`): proper prime powers (`Solution.lean`) and `15, 21`
  (`Sporadic.lean`).
* **Sufficiency**: square-free orders (`SquareFree.lean`) together with the dispatcher
  (`Dispatch.lean`), the finite kernel-checked seeds (`Seeds3.lean`), the `9 q` base family
  (`NineBase.lean`), and the two-prime-power hole-closing family (`HolesClose.lean`).

## Main results

* `allOdd_bases` — unconditional construction of `Bases`.
* `cyclic_ham_decomp_odd_imp` — necessity.
* `cyclic_ham_decomp_odd_iff` — **complete unconditional classification for all odd `n ≥ 3`.**
-/

namespace AutoMath.OpenDiscovery.AllOdd

open AutoMath.OpenDiscovery.SquareFree

/-- The hole exceptions are seeds. -/
theorem pbase_of_mem_EXC_H {n : ℕ} (h : n ∈ EXC_H) : PBase n := by
  simp only [EXC_H, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  exacts [seedBase_225, seedBase_441, seedBase_675, seedBase_1089, seedBase_1125,
    seedBase_1225, seedBase_1323, seedBase_1521, seedBase_2025, seedBase_2601, seedBase_3025,
    seedBase_3249, seedBase_4225, seedBase_4761, seedBase_5929]

/-- `9 q` for the primes `11 ≤ q ≤ 19` are seeds. -/
theorem pbase_nine_small {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) (h23 : q < 23) :
    PBase (3 ^ 2 * q) := by
  have key : ∀ r < 23, 11 ≤ r ∧ r.Prime → r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 := by decide
  rcases key q h23 ⟨h11, hq⟩ with rfl | rfl | rfl | rfl
  · exact seedBase_99
  · exact seedBase_117
  · exact seedBase_153
  · exact seedBase_171

/-- **Unconditional `Bases`.** All two-prime-power bases, `9 q` bases, and finite seeds. -/
theorem allOdd_bases : Bases where
  holes p q a b hp hq hp2 hq2 hpq ha hb := by
    by_cases h : p ^ a * q ^ b ∈ EXC_H
    · exact pbase_of_mem_EXC_H h
    · exact pbase_holes p q a b hp hq hp2 hq2 hpq ha hb h
  nine q hq h11 := by
    by_cases h23 : 23 ≤ q
    · exact pbase_nine_ge_23 q hq h23
    · exact pbase_nine_small hq h11 (by omega)
  s45 := seedBase_45
  s63 := seedBase_63
  s189 := seedBase_189
  s567 := seedBase_567
  s75 := seedBase_75
  s147 := seedBase_147
  s375 := seedBase_375
  s135 := seedBase_135
  s245 := seedBase_245
  s405 := seedBase_405
  s1215 := seedBase_1215
  s35 := invP_35
  i315 := invP_315
  i525 := invP_525
  i2625 := invP_2625
  i735 := invP_735

/-- **Necessity.** If `T_n` (`n ≥ 3` odd) has a cyclic Hamilton decomposition,
then `n` is not a proper prime power and `n ∉ {15, 21}`. -/
theorem cyclic_ham_decomp_odd_imp (n : ℕ) (hodd : Odd n) (hF : ∃ F, IsCyclicHamDecomp n F) :
    (¬ ∃ p k, p.Prime ∧ 2 ≤ k ∧ n = p ^ k) ∧ n ≠ 15 ∧ n ≠ 21 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, k, hp, hk, rfl⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨t, ht⟩ := hodd
      have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      rw [ht] at h2; omega
    exact target_proof p k hp hp2 hk hF
  · rintro rfl; exact no_cyclic_ham_decomp_15 hF
  · rintro rfl; exact no_cyclic_ham_decomp_21 hF

/-- **Complete unconditional classification of cyclic Hamilton cycle decompositions of carousel
tournaments `T_n` for all odd `n ≥ 3` (Directed Buratti–Del Fra Theorem).** -/
theorem cyclic_ham_decomp_odd_iff (n : ℕ) (hodd : Odd n) (hn : 3 ≤ n) :
    (∃ F, IsCyclicHamDecomp n F) ↔
      (¬ ∃ p k, p.Prime ∧ 2 ≤ k ∧ n = p ^ k) ∧ n ≠ 15 ∧ n ≠ 21 :=
  classify_of_bases allOdd_bases n hodd hn

end AutoMath.OpenDiscovery.AllOdd
