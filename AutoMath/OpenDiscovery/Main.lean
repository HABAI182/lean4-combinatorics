import AutoMath.OpenDiscovery.Statement
import AutoMath.OpenDiscovery.Solution
import AutoMath.OpenDiscovery.Sporadic
import AutoMath.OpenDiscovery.Constructive
import AutoMath.OpenDiscovery.Constructive5
import AutoMath.OpenDiscovery.ConstructivePQ

/-!
# Complete Self-Contained Classification for All Odd Semiprimes `T_{pq}` and Minimality of `n = 33`

Top-level closure module combining:
* `Solution.lean` — non-existence for all odd prime powers `T_{p^k}` (`k ≥ 2`),
* `Sporadic.lean` — non-existence for the sporadic non-prime-power orders `T_15` and `T_21`,
* `Constructive.lean` — existence for `T_{3q}` (`q ≥ 11` prime), `T_33`, and `T_35`,
* `Constructive5.lean` — existence for `T_{5q}` (`q ≥ 7` prime),
* `ConstructivePQ.lean` — unified elementary existence for `T_{pq}` (`7 ≤ p < q` prime).

## Main results

* `cyclic_ham_decomp_three_mul_iff`: for every odd prime `q`, `T_{3q}` admits a cyclic Hamilton
  cycle decomposition if and only if `11 ≤ q`.
* `cyclic_ham_decomp_five_mul_iff`: for every odd prime `q`, `T_{5q}` admits a cyclic Hamilton
  cycle decomposition if and only if `7 ≤ q`.
* `cyclic_ham_decomp_semiprime_iff`: for any odd primes `p, q`, `T_{pq}` admits a cyclic Hamilton
  cycle decomposition if and only if `p ≠ q ∧ p * q ≠ 15 ∧ p * q ≠ 21` (100% self-contained).
* `min_composite_order_33`: every odd composite integer `n ≥ 3` for which `T_n` admits a cyclic
  Hamilton cycle decomposition satisfies `33 ≤ n` (paired with `exists_cyclic_ham_decomp_33`,
  establishing `n = 33` as the exact minimum composite order).
-/

namespace AutoMath.OpenDiscovery

/-- **Complete classification for `p = 3`.**
For every odd prime `q`, the carousel tournament `T_{3q}` admits a cyclic Hamilton cycle
decomposition if and only if `11 ≤ q`. -/
theorem cyclic_ham_decomp_three_mul_iff (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (∃ F, IsCyclicHamDecomp (3 * q) F) ↔ 11 ≤ q := by
  constructor
  · intro h
    by_contra hlt
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    have hcases : q = 3 ∨ q = 5 ∨ q = 7 := by
      have hne4 : q ≠ 4 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 4) hq
      have hne6 : q ≠ 6 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 6) hq
      have hne8 : q ≠ 8 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 8) hq
      have hne9 : q ≠ 9 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 9) hq
      have hne10 : q ≠ 10 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 10) hq
      omega
    rcases hcases with rfl | rfl | rfl
    · exact target_proof 3 2 Nat.prime_three (by decide) le_rfl h
    · exact no_cyclic_ham_decomp_15 h
    · exact no_cyclic_ham_decomp_21 h
  · intro hq11
    exact exists_cyclic_ham_decomp_three_mul q hq hq11

/-- **Complete classification for `p = 5`.**
For every odd prime `q`, the carousel tournament `T_{5q}` admits a cyclic Hamilton cycle
decomposition if and only if `7 ≤ q`. -/
theorem cyclic_ham_decomp_five_mul_iff (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (∃ F, IsCyclicHamDecomp (5 * q) F) ↔ 7 ≤ q := by
  constructor
  · intro h
    by_contra hlt
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    have hcases : q = 3 ∨ q = 5 := by
      have hne4 : q ≠ 4 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 4) hq
      have hne6 : q ≠ 6 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 6) hq
      omega
    rcases hcases with rfl | rfl
    · exact no_cyclic_ham_decomp_15 h
    · exact target_proof 5 2 Nat.prime_five (by decide) le_rfl h
  · intro hq7
    exact exists_cyclic_ham_decomp_five_mul q hq hq7

/-- **Complete self-contained classification for all odd semiprimes `T_{pq}`.**
For any odd primes `p` and `q`, `T_{pq}` admits a cyclic Hamilton cycle decomposition if and only
if `p ≠ q`, `p * q ≠ 15`, and `p * q ≠ 21`. -/
theorem cyclic_ham_decomp_semiprime_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    (∃ F, IsCyclicHamDecomp (p * q) F) ↔ p ≠ q ∧ p * q ≠ 15 ∧ p * q ≠ 21 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [← pow_two] at h
      exact target_proof p 2 hp hp2 le_rfl h
    · intro h15
      rw [h15] at h
      exact no_cyclic_ham_decomp_15 h
    · intro h21
      rw [h21] at h
      exact no_cyclic_ham_decomp_21 h
  · rintro ⟨hne, h15, h21⟩
    have hordered : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ 2 → b ≠ 2 → a < b →
        a * b ≠ 15 → a * b ≠ 21 → ∃ F, IsCyclicHamDecomp (a * b) F := by
      intro a b ha hb ha2 hb2 hab hab15 hab21
      have ha3 : 3 ≤ a := by have := ha.two_le; omega
      by_cases ha3eq : a = 3
      · subst ha3eq
        have hb11 : 11 ≤ b := by
          have hne4 : b ≠ 4 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 4) hb
          have hne6 : b ≠ 6 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 6) hb
          have hne8 : b ≠ 8 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 8) hb
          have hne9 : b ≠ 9 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 9) hb
          have hne10 : b ≠ 10 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 10) hb
          omega
        exact exists_cyclic_ham_decomp_three_mul b hb hb11
      · by_cases ha5eq : a = 5
        · subst ha5eq
          have hb7 : 7 ≤ b := by
            have hne6 : b ≠ 6 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 6) hb
            omega
          exact exists_cyclic_ham_decomp_five_mul b hb hb7
        · have ha7 : 7 ≤ a := by
            have hne4 : a ≠ 4 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 4) ha
            have hne6 : a ≠ 6 := fun e => by subst e; exact (by decide : ¬ Nat.Prime 6) ha
            omega
          exact exists_cyclic_ham_decomp_prime_mul a b ha hb ha7 hab
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · exact hordered p q hp hq hp2 hq2 hpq h15 h21
    · rw [Nat.mul_comm]
      exact hordered q p hq hp hq2 hp2 hqp (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])

/-- **Exact minimality of `n = 33`.**
Every odd composite integer `n ≥ 3` such that `T_n` admits a cyclic Hamilton cycle decomposition
satisfies `33 ≤ n`. Together with `exists_cyclic_ham_decomp_33`, this proves that `n = 33` is the
smallest odd composite order admitting a cyclic Hamilton cycle decomposition. -/
theorem min_composite_order_33 (n : ℕ) (hodd : Odd n) (hn : 3 ≤ n) (hcomp : ¬ n.Prime)
    (h : ∃ F, IsCyclicHamDecomp n F) : 33 ≤ n := by
  by_contra hlt
  obtain ⟨m, rfl⟩ := hodd
  have hcases :
      2 * m + 1 = 9 ∨ 2 * m + 1 = 15 ∨ 2 * m + 1 = 21 ∨ 2 * m + 1 = 25 ∨ 2 * m + 1 = 27 := by
    have hp3 : ¬ (2 * m + 1 = 3) := fun e => hcomp (e ▸ by decide)
    have hp5 : ¬ (2 * m + 1 = 5) := fun e => hcomp (e ▸ by decide)
    have hp7 : ¬ (2 * m + 1 = 7) := fun e => hcomp (e ▸ by decide)
    have hp11 : ¬ (2 * m + 1 = 11) := fun e => hcomp (e ▸ by decide)
    have hp13 : ¬ (2 * m + 1 = 13) := fun e => hcomp (e ▸ by decide)
    have hp17 : ¬ (2 * m + 1 = 17) := fun e => hcomp (e ▸ by decide)
    have hp19 : ¬ (2 * m + 1 = 19) := fun e => hcomp (e ▸ by decide)
    have hp23 : ¬ (2 * m + 1 = 23) := fun e => hcomp (e ▸ by decide)
    have hp29 : ¬ (2 * m + 1 = 29) := fun e => hcomp (e ▸ by decide)
    have hp31 : ¬ (2 * m + 1 = 31) := fun e => hcomp (e ▸ by decide)
    omega
  rcases hcases with heq | heq | heq | heq | heq
  · rw [heq] at h
    exact target_proof 3 2 Nat.prime_three (by decide) le_rfl h
  · rw [heq] at h
    exact no_cyclic_ham_decomp_15 h
  · rw [heq] at h
    exact no_cyclic_ham_decomp_21 h
  · rw [heq] at h
    exact target_proof 5 2 Nat.prime_five (by decide) le_rfl h
  · rw [heq] at h
    exact target_proof 3 3 Nat.prime_three (by decide) (by decide) h

end AutoMath.OpenDiscovery
