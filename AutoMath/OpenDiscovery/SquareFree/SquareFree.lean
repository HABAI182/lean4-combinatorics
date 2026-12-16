import AutoMath.OpenDiscovery.SquareFree.Bases
import AutoMath.OpenDiscovery.Sporadic
import Mathlib.Algebra.Squarefree.Basic

/-!
# Theorem SF: all square-free odd orders

**Theorem SF.** For every square-free odd `n ≥ 3`, the carousel tournament `T_n` has a cyclic
Hamilton decomposition if and only if `n ≠ 15` and `n ≠ 21`.

* "Only if" is the frozen `Sporadic.lean` (`no_cyclic_ham_decomp_15`,
  `no_cyclic_ham_decomp_21`).
* Primes: the empty decomposition (`exists_cyclicHamDecomp_prime`); `n = 33`: the frozen
  `exists_cyclic_ham_decomp_33`.
* Otherwise write `n = s · t` with `s = gcd (n, 105)`, so that every prime factor of `t` is
  `≥ 11` (`exists_split`). A base `m₀ ∣ n` carrying `Inv_SF` is chosen by `s`
  (`Bases.lean`): `D(q)` (`s = 1`), `D(3q)` with `q ≠ 11` (`s = 3`), `D(5q)`, `D(7)`,
  `D(15q)`, `D(21q)`, `D(35)`, `D(105)`. The remaining primes, all `≥ 11`, are introduced one
  at a time by `INTRO(p)` (`invSF_mul_of_prime_ge_11_factors`, strong induction on the
  cofactor), and the final decomposition yields a cyclic Hamilton decomposition.
-/

namespace AutoMath.OpenDiscovery.SquareFree

/-! ### Arithmetic of square-free numbers -/

theorem not_mul_self_dvd {n p : ℕ} (hsf : Squarefree n) (hp : p.Prime) : ¬ p * p ∣ n :=
  fun h => hp.one_lt.ne' (Nat.isUnit_iff.mp (hsf p h))

theorem eleven_le_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h7 : p ≠ 7) : 11 ≤ p := by
  by_contra h
  have key : ∀ p < 11, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by decide
  rcases key p (by omega) hp with rfl | rfl | rfl | rfl <;> contradiction

/-- Every prime factor of `t` is at least `11`. -/
def BigFactors (t : ℕ) : Prop := ∀ p, p.Prime → p ∣ t → 11 ≤ p

theorem BigFactors.of_dvd {t t' : ℕ} (h : BigFactors t) (ht : t' ∣ t) : BigFactors t' :=
  fun p hp hpt => h p hp (hpt.trans ht)

theorem BigFactors.odd {t : ℕ} (h : BigFactors t) : Odd t := by
  refine Nat.odd_iff.mpr ?_
  by_contra hc
  have := h 2 Nat.prime_two (by omega)
  omega

theorem coprime_of_squarefree_mul {m t : ℕ} (hsf : Squarefree (m * t)) : Nat.Coprime m t :=
  Nat.coprime_of_dvd fun _ hp hm ht => not_mul_self_dvd hsf hp (Nat.mul_dvd_mul hm ht)

/-! ### Introducing the primes `≥ 11` -/

/-- **Induction on the extra primes.** If `Inv_SF(m₀)` holds and `t` is square-free, coprime to
`m₀`, with all prime factors `≥ 11`, then `Inv_SF(m₀ t)` holds: peel off `p = minFac t` and
apply `INTRO(p)` (`intro_prime_ge_11`). -/
theorem invSF_mul_of_prime_ge_11_factors {m₀ : ℕ} (hodd : Odd m₀) (h5 : 5 ≤ m₀)
    (I : Nonempty (InvSF m₀)) :
    ∀ t : ℕ, Squarefree t → Nat.Coprime m₀ t → BigFactors t → Nonempty (InvSF (m₀ * t)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro hsf hcop hbig
  rcases Nat.lt_or_ge t 2 with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact absurd hsf not_squarefree_zero
    · simpa using I
  · have hp : t.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨t', ht'⟩ := Nat.minFac_dvd t
    set p := t.minFac
    have hp11 := hbig p hp (Nat.minFac_dvd t)
    have ht'0 : t' ≠ 0 := by
      rintro rfl
      omega
    have hdvd : t' ∣ t := ⟨p, by rw [ht', Nat.mul_comm]⟩
    have hlt : t' < t := by
      have := Nat.mul_le_mul_right t' hp.two_le
      omega
    obtain ⟨I'⟩ := ih t' hlt (hsf.squarefree_of_dvd hdvd) (hcop.coprime_dvd_right hdvd)
      (hbig.of_dvd hdvd)
    have hpm : ¬ p ∣ m₀ * t' := by
      intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact hp.one_lt.ne' (Nat.dvd_one.mp
          (Nat.Coprime.gcd_eq_one hcop ▸ Nat.dvd_gcd h (Nat.minFac_dvd t)))
      · exact not_mul_self_dvd hsf hp (ht' ▸ Nat.mul_dvd_mul_left p h)
    have h5' : 5 ≤ m₀ * t' := le_trans h5 (Nat.le_mul_of_pos_right m₀ (by omega))
    have := intro_prime_ge_11 (hodd.mul (hbig.of_dvd hdvd).odd) h5' hp hp11 hpm I'
    rwa [ht', show m₀ * (p * t') = p * (m₀ * t') by ring]

/-- `INTRO` all primes of a cofactor `t` with `Squarefree (m₀ t)` onto a base `m₀`. -/
theorem invSF_of_base {m₀ t : ℕ} (I : Nonempty (InvSF m₀)) (hodd : Odd m₀) (h5 : 5 ≤ m₀)
    (hsf : Squarefree (m₀ * t)) (hbig : BigFactors t) : Nonempty (InvSF (m₀ * t)) :=
  invSF_mul_of_prime_ge_11_factors hodd h5 I t (Squarefree.of_mul_right hsf)
    (coprime_of_squarefree_mul hsf) hbig

/-- A base `s q` for a prime `q ∣ t`, then `INTRO` the rest of `t`. -/
theorem invSF_via_prime {s t q : ℕ} (I : Nonempty (InvSF (s * q))) (hq : q.Prime) (hqt : q ∣ t)
    (hs : Odd s) (hsf : Squarefree (s * t)) (hbig : BigFactors t) :
    Nonempty (InvSF (s * t)) := by
  obtain ⟨t', rfl⟩ := hqt
  have hq11 := hbig q hq (dvd_mul_right q t')
  have hs1 : 1 ≤ s := by obtain ⟨j, rfl⟩ := hs; omega
  rw [← Nat.mul_assoc] at hsf ⊢
  exact invSF_of_base I (hs.mul (hq.odd_of_ne_two (by omega)))
    (le_trans (by omega : 5 ≤ 1 * q) (Nat.mul_le_mul_right q hs1)) hsf
    (hbig.of_dvd (dvd_mul_left t' q))

/-! ### Splitting off the primes `3, 5, 7` -/

/-- `n = s · t` with `s ∣ 105` and all prime factors of `t` at least `11`. -/
theorem exists_split {n : ℕ} (hodd : Odd n) (hsf : Squarefree n) :
    ∃ s t, n = s * t ∧ s ∈ [1, 3, 5, 7, 15, 21, 35, 105] ∧ BigFactors t := by
  have hg := Nat.gcd_dvd_right n 105
  have hgn := Nat.gcd_dvd_left n 105
  refine ⟨Nat.gcd n 105, n / Nat.gcd n 105, (Nat.mul_div_cancel' hgn).symm, ?_, ?_⟩
  · have key : ∀ d < 106, d ∣ 105 → d ∈ [1, 3, 5, 7, 15, 21, 35, 105] := by decide
    exact key _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hg)) hg
  · intro p hp hpt
    have hpn : p ∣ n := hpt.trans (Nat.div_dvd_of_dvd hgn)
    have small : p ∣ 105 → False := fun h105 => not_mul_self_dvd hsf hp (by
      rw [← Nat.mul_div_cancel' hgn]
      exact Nat.mul_dvd_mul (Nat.dvd_gcd hpn h105) hpt)
    refine eleven_le_of_prime hp ?_ ?_ ?_ ?_ <;> rintro rfl
    · obtain ⟨j, rfl⟩ := hodd
      omega
    all_goals exact small (by norm_num)

/-! ### Theorem SF -/

/-- Every square-free odd `n ≥ 3` that is not prime and not in `{15, 21, 33}` carries
`Inv_SF(n)`. -/
theorem invSF_of_squarefree {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hsf : Squarefree n)
    (hnp : ¬ n.Prime)
    (h15 : n ≠ 15) (h21 : n ≠ 21) (h33 : n ≠ 33) : Nonempty (InvSF n) := by
  obtain ⟨s, t, rfl, hs, hbig⟩ := exists_split hodd hsf
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at hsf
  have hmin : t ≠ 1 → (t.minFac).Prime ∧ t.minFac ∣ t := fun h =>
    ⟨Nat.minFac_prime h, Nat.minFac_dvd t⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `s = 1`: base `D(q)`, `q = minFac t`
    have ht1 : t ≠ 1 := by rintro rfl; omega
    obtain ⟨hq, hqt⟩ := hmin ht1
    exact invSF_via_prime (by simpa using invSF_prime hq (by have := hbig _ hq hqt; omega)) hq
      hqt odd_one hsf hbig
  · -- `s = 3`: base `D(3q)` with a prime `q ∣ t`, `q ≠ 11`
    have ht1 : t ≠ 1 := by rintro rfl; exact hnp (by simpa using Nat.prime_three)
    have ht11 : t ≠ 11 := by rintro rfl; exact h33 rfl
    obtain ⟨q, hq, hqt, hq11⟩ : ∃ q, q.Prime ∧ q ∣ t ∧ q ≠ 11 := by
      by_cases h11 : 11 ∣ t
      · obtain ⟨t₁, rfl⟩ := h11
        have ht₁ : t₁ ≠ 1 := by rintro rfl; exact ht11 rfl
        refine ⟨t₁.minFac, Nat.minFac_prime ht₁, (Nat.minFac_dvd t₁).trans (dvd_mul_left _ _),
          fun he => not_mul_self_dvd hsf (by decide : Nat.Prime 11) ?_⟩
        have := Nat.minFac_dvd t₁
        rw [he] at this
        exact (Nat.mul_dvd_mul_left 11 this).trans (dvd_mul_left _ _)
      · exact ⟨t.minFac, (hmin ht1).1, (hmin ht1).2, fun he => h11 (he ▸ (hmin ht1).2)⟩
    have hq13 : 13 ≤ q := by
      have := hbig q hq hqt
      obtain ⟨j, rfl⟩ := hq.odd_of_ne_two (by omega)
      omega
    exact invSF_via_prime (invSF_three_mul hq hq13) hq hqt (by decide) hsf hbig
  · -- `s = 5`: base `D(5q)`
    have ht1 : t ≠ 1 := by rintro rfl; exact hnp (by simpa using Nat.prime_five)
    obtain ⟨hq, hqt⟩ := hmin ht1
    exact invSF_via_prime (invSF_five_mul hq (hbig _ hq hqt)) hq hqt (by decide) hsf hbig
  · -- `s = 7`: base `D(7)`
    exact invSF_of_base (invSF_prime (by decide) le_rfl) (by decide) (by norm_num) hsf hbig
  · -- `s = 15`: base `D(15q)`
    have ht1 : t ≠ 1 := by rintro rfl; exact h15 rfl
    obtain ⟨hq, hqt⟩ := hmin ht1
    exact invSF_via_prime (invSF_fifteen_mul hq (hbig _ hq hqt)) hq hqt (by decide) hsf hbig
  · -- `s = 21`: base `D(21q)`
    have ht1 : t ≠ 1 := by rintro rfl; exact h21 rfl
    obtain ⟨hq, hqt⟩ := hmin ht1
    exact invSF_via_prime (invSF_twentyone_mul hq (hbig _ hq hqt)) hq hqt (by decide) hsf hbig
  · -- `s = 35`: seed `D(35)`
    exact invSF_of_base invSF_35 (by decide) (by norm_num) hsf hbig
  · -- `s = 105`: seed `D(105)`
    exact invSF_of_base invSF_105 (by decide) (by norm_num) hsf hbig

/-- **Complete classification for all square-free odd carousel tournaments `T_n`.**
For every square-free odd integer `n ≥ 3`, the carousel tournament `T_n` admits a cyclic
Hamilton cycle decomposition if and only if `n ≠ 15` and `n ≠ 21`. -/
theorem cyclic_ham_decomp_squarefree_iff (n : ℕ) (hodd : Odd n) (hn : 3 ≤ n)
    (hsf : Squarefree n) :
    (∃ F, IsCyclicHamDecomp n F) ↔ n ≠ 15 ∧ n ≠ 21 := by
  constructor
  · rintro hF
    refine ⟨?_, ?_⟩ <;> rintro rfl
    exacts [no_cyclic_ham_decomp_15 hF, no_cyclic_ham_decomp_21 hF]
  · rintro ⟨h15, h21⟩
    by_cases hp : n.Prime
    · exact exists_cyclicHamDecomp_prime hp (by rintro rfl; omega)
    by_cases h33 : n = 33
    · subst h33
      exact exists_cyclic_ham_decomp_33
    obtain ⟨I⟩ := invSF_of_squarefree hodd hn hsf hp h15 h21 h33
    exact I.decomp.exists_cyclicHamDecomp hodd hn

end AutoMath.OpenDiscovery.SquareFree
