import AutoMath.OpenDiscovery.AllOdd.Intro57
import AutoMath.OpenDiscovery.AllOdd.HolesFull
import AutoMath.OpenDiscovery.SquareFree.SquareFree
import AutoMath.OpenDiscovery.Solution

/-!
# The dispatcher and Theorem R (reachability) for all odd orders

This file assembles `Inv_P(n)` for every odd `n` that is neither square-free nor a prime power,
from a bundle `Bases` of base families:

* `holes` — `p ^ a q ^ b` with `a, b ≥ 2` (`D(Q)^holes` followed by `INTRO(P)`);
* `nine` — `9 q` for primes `q ≥ 11` (`INTRO(9)` on `D(q)`);
* the finite seeds of `Seeds3.lean`.

Everything else is proved here: the bases `W(3; P)`, `W(5; P)`, `W(7; 3 ^ a)` (`WBase.lean`),
`D(q)` followed by `INTRO(p ^ a)` (`SelBuild.lean`), `INTRO(5)` / `INTRO(7)` on `W(3; P)`
(`Intro57.lean`), the square-free bases (`SquareFree.lean`), and the peeling induction.

**Dispatcher (Theorem R).** Strong induction on `n`.

* If a prime `r ≥ 11` divides `n`, write `n = r ^ e m` with `r ∤ m`.
  * `m` a prime power: two prime factors (`pbase_two`).
  * `m` not square-free: induction, then `INTRO(r ^ e)`.
  * `m` square-free, `m ∉ {15, 21, 33}`: Theorem SF, then `INTRO(r ^ e)`.
  * `m = 15`, `21`: `INTRO(5)`, `INTRO(7)` on `W(3; r ^ e)`; `m = 33`: `INTRO(11)` on
    `W(3; r ^ e)`.
* Otherwise `n = 3 ^ a 5 ^ b 7 ^ c`; the cases are listed in `invP_357`.

Spare-safety for primes `≥ 11` is part of `Inv_P`; for the powers `25, 27, 49, …` it is needed
only on two-prime bases, which carry it (`PBase`).

## Main results

* `introP_invP_of` — `INTRO(p ^ e)` needing spare-safety only for `p ^ e`.
* `pbase_prime_mul` — `D(q)` followed by `INTRO(p ^ a)`.
* `pbase_two` — every non-square-free `p ^ a q ^ b`.
* `invP_main` — every odd non-square-free non-prime-power `n`.
* `classify_of_bases` — the classification, given `Bases`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-- `Inv_P(n)` with prime-power spare-safety. -/
def PBase (n : ℕ) : Prop := ∃ I : InvP n, I.PowSafe

/-- **The base families** used by the dispatcher. -/
structure Bases : Prop where
  holes : ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q → 2 ≤ a → 2 ≤ b →
    PBase (p ^ a * q ^ b)
  nine : ∀ q : ℕ, q.Prime → 11 ≤ q → PBase (3 ^ 2 * q)
  s45 : PBase 45
  s63 : PBase 63
  s189 : PBase 189
  s567 : PBase 567
  s75 : PBase 75
  s147 : PBase 147
  s375 : PBase 375
  s135 : PBase 135
  s245 : PBase 245
  s405 : PBase 405
  s1215 : PBase 1215
  s35 : PBase 35
  i315 : Nonempty (InvP (7 * 45))
  i525 : Nonempty (InvP (7 * 75))
  i2625 : Nonempty (InvP (7 * 375))
  i735 : Nonempty (InvP (5 * 147))


/-! ### Peeling one prime power -/

section Peel

/-- **Lemma P (`INTRO(p ^ e)`) with spare-safety for `p ^ e` only.** As `introP_invP`, but the
hypothesis is only that one spare is not divisible by `p ^ e`. -/
theorem introP_invP_of {k p e : ℕ} (I : InvP (2 * k + 1))
    (hI : ¬ p ^ e ∣ I.v ∨ ∃ g, I.g? = some g ∧ ¬ p ^ e ∣ g) (hk : 2 ≤ k)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hpm : ¬ p ∣ 2 * k + 1)
    (h3 : p ^ e ≠ 3) (h5 : p ^ e ≠ 5) (h7 : p ^ e ≠ 7) (h9 : p ^ e ≠ 9) :
    ∃ J : InvP (p ^ e * (2 * k + 1)), J.u = anchorLift (2 * k + 1) p I.u ∧ J.PowSafe := by
  classical
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hmk : (2 * k + 1 - 1) / 2 = k := by omega
  have hK : p ^ (e - 1) + 4 ≤ (p ^ e - 1) / 2 := L3_K_ge hp hp2 he h3 h5 h7 h9
  have hP11 : 11 ≤ p ^ e := by
    have h := hK
    have h1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
    generalize p ^ e = P at h ⊢
    generalize p ^ (e - 1) = M at h h1
    omega
  set D := PDecomp.ofDecomp I.decomp with hD
  have hfreeU : ∀ {y}, I.decomp.IsFree y → ¬ D.Uses y := fun hy h =>
    hy.2.2 (Decomp.mem_used.mpr h)
  have hu1 := I.hu.1
  have huk : I.u ≤ k := by have := I.hu.2.1; omega
  have hucop := coprime_of_isFree I.hu
  -- the spare with `P ∤ w`
  obtain ⟨w, hwF, hwu, hwu2, hwP⟩ : ∃ w, I.decomp.IsFree w ∧ w ≠ I.u ∧
      w ≠ fold (2 * k + 1) (2 * I.u) ∧ ¬ p ^ e ∣ w := by
    rcases hI with h | ⟨g, hg, hgP⟩
    · exact ⟨I.v, I.hv, I.hvu, I.hvu', h⟩
    · obtain ⟨hgF, hgu, hgu2, -⟩ := I.hg g hg
      exact ⟨g, hgF, hgu, hgu2, hgP⟩
  have hw1 := hwF.1
  have hwk : w ≤ k := by have := hwF.2.1; omega
  obtain ⟨BM, Sf, Sb, hBM⟩ := exists_mBlockP_of_odd_ge_11 (2 * k + 1) (p ^ e) w hm
    (odd_of_prime hp hp2).pow hP11
    (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)) hw1 hwF.2.1
    (coprime_of_isFree hwF) hwP
  -- the reserved anchor pair
  have hK1 : 1 ≤ (p ^ e - 1) / 2 := by omega
  obtain ⟨hA1, hA2, hpA1, hpA2, -, -, -⟩ := persist_anchor (m := 2 * k + 1) hm (by omega) hp hp2
    hpm he hK1 hu1 (by omega) hucop
  obtain ⟨hne, h21, h2k, -⟩ := anchor hk hu1 huk hucop
  set a := anchorLift (2 * k + 1) p I.u with ha
  set a₂ := fold (p ^ e * (2 * k + 1)) (2 * a) with ha₂
  set R : Finset ℕ := {a, a₂} with hR
  have hRp : ∀ z ∈ R, ¬ p ∣ z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hpA1
    · rw [mem_singleton.mp hz]; exact hpA2
  have hR2 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * I.u)) →
      z' ∈ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * I.u)) → z = z' := by
    have hnot : a ∉ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * I.u)) := fun h =>
      ne_of_mem_lifts hm hu1 (by omega) h21 (by omega) hne hA1 h rfl
    intro z hz z' hz' h h'
    rcases mem_insert.mp hz with rfl | hz
    · exact absurd h hnot
    rcases mem_insert.mp hz' with rfl | hz'
    · exact absurd h' hnot
    rw [mem_singleton.mp hz, mem_singleton.mp hz']
  obtain ⟨-, hbf, hbb⟩ := mBlock_v_budget hBM hp hp2 he h3 h5 h7 h9
  obtain ⟨S, H, hSu, hSv, hSg⟩ := exists_selSpec D hk hp hp2 he hpm h3 h5 h7 h9 hu1 huk hucop
    (hfreeU I.hu) (hfreeU I.hu') hw1 hwk (hfreeU hwF) hwu hwu2 card_le_two hRp hR2 hbf hbb
  rw [← hSv] at hBM
  exact introP_preserve I H hSu hSg (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) hBM h3 h5 h7 h9

/-- A prime power `p ^ e ∉ {3, 5, 7, 9}` of an odd prime is at least `11`. -/
theorem eleven_le_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (h3 : p ^ e ≠ 3)
    (h5 : p ^ e ≠ 5) (h7 : p ^ e ≠ 7) (h9 : p ^ e ≠ 9) : 11 ≤ p ^ e := by
  have ho : Odd (p ^ e) := (odd_of_prime hp hp2).pow
  have h1 : p ≤ p ^ e := Nat.le_self_pow (by omega) p
  have h2 := hp.two_le
  obtain ⟨t, ht⟩ := ho
  omega

/-- **Peel.** `INTRO(p ^ e)` on `Inv_P(m)` (`m ≥ 5` odd, `p ∤ m`, `p ^ e ∉ {3, 5, 7, 9}`) with
spare-safety for `p ^ e`. -/
theorem peel {m p e : ℕ} (I : InvP m) (hm : Odd m) (hm5 : 5 ≤ m) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) (hpm : ¬ p ∣ m) (h3 : p ^ e ≠ 3) (h5 : p ^ e ≠ 5) (h7 : p ^ e ≠ 7)
    (h9 : p ^ e ≠ 9) (hI : ¬ p ^ e ∣ I.v ∨ ∃ g, I.g? = some g ∧ ¬ p ^ e ∣ g) :
    PBase (p ^ e * m) := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨J, -, hJ⟩ := introP_invP_of I hI (by omega) hp hp2 he hpm h3 h5 h7 h9
  exact ⟨J, hJ⟩

/-- Peel a prime power of a prime `r ≥ 11` (spare-safety of `Inv_P`). -/
theorem peel_big {m r e : ℕ} (I : InvP m) (hm : Odd m) (hm5 : 5 ≤ m) (hr : r.Prime)
    (hr11 : 11 ≤ r) (he : 1 ≤ e) (hrm : ¬ r ∣ m) : PBase (r ^ e * m) := by
  have hle : r ≤ r ^ e := Nat.le_self_pow (by omega) r
  exact peel I hm hm5 hr (by omega) he hrm (by omega) (by omega) (by omega) (by omega)
    (spareSafeP_of_spareSafe_large I.hsafe hr he hr11 hrm)

/-- Peel any prime power `≥ 11` from a base with prime-power spare-safety. -/
theorem peel_pow {m p e : ℕ} (h : PBase m) (hm : Odd m) (hm5 : 5 ≤ m) (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 1 ≤ e) (hpm : ¬ p ∣ m) (h3 : p ^ e ≠ 3) (h5 : p ^ e ≠ 5)
    (h7 : p ^ e ≠ 7) (h9 : p ^ e ≠ 9) : PBase (p ^ e * m) := by
  obtain ⟨I, hI⟩ := h
  exact peel I hm hm5 hp hp2 he hpm h3 h5 h7 h9
    (hI p e hp he (eleven_le_pow hp hp2 he h3 h5 h7 h9) hpm)

end Peel

/-! ### The prime base `D(q)` -/

/-- **`D(q)`, `q ≥ 7` prime**: no blocks, anchor `(q - 1) / 2` (`fold q (q - 1) = 1`), spare `2`. -/
theorem pbase_prime {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) : PBase q := by
  have hodd := hq.odd_of_ne_two (by omega)
  have hf := fold_two_mul_half hodd (by omega)
  have hu : (primeDecomp q hq).IsFree ((q - 1) / 2) := primeDecomp_isFree hq (by omega) le_rfl
  have hu' : (primeDecomp q hq).IsFree (fold q (2 * ((q - 1) / 2))) := by
    rw [hf]; exact primeDecomp_isFree hq le_rfl (by omega)
  have hv : (primeDecomp q hq).IsFree 2 := primeDecomp_isFree hq (by omega) (by omega)
  have hs : SpareSafeP q 2 none := spareSafeP_of_lt_eleven none ⟨by omega, by omega⟩
  exact ⟨{ decomp := primeDecomp q hq
           u := (q - 1) / 2
           v := 2
           g? := none
           hu := hu
           hu' := hu'
           huu' := by rw [hf]; omega
           hv := hv
           hvu := by omega
           hvu' := by rw [hf]; omega
           hg := fun _ hg => by cases hg
           hsafe := spareSafe_of_spareSafeP hs }, hs⟩

/-! ### Arithmetic helpers -/

section Arith

/-- `n` is a prime power `p ^ k`, `k ≥ 1`. -/
def IsPP (n : ℕ) : Prop := ∃ p k, p.Prime ∧ 1 ≤ k ∧ n = p ^ k

theorem not_dvd_prime_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ p ∣ q ^ k := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

theorem not_dvd_mul {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hp).mp h).elim ha hb

/-- `n = r ^ e m` with `r ∤ m` (`e` the multiplicity of `r`). -/
theorem exists_split {n r : ℕ} (hn : n ≠ 0) (hr : r.Prime) :
    ∃ e m, n = r ^ e * m ∧ ¬ r ∣ m ∧ (r ∣ n → 1 ≤ e) :=
  ⟨n.factorization r, ordCompl[r] n, (Nat.ordProj_mul_ordCompl_eq_self n r).symm,
    (Nat.Prime.coprime_iff_not_dvd hr).mp (Nat.coprime_ordCompl hr hn),
    fun h => hr.factorization_pos_of_dvd hn h⟩

/-- `r ^ e m` (`r ∤ m`, `e ≥ 1`) is square-free iff `e = 1` and `m` is square-free. -/
theorem squarefree_pow_mul_iff {r e m : ℕ} (hr : r.Prime) (he : 1 ≤ e) (hrm : ¬ r ∣ m) :
    Squarefree (r ^ e * m) ↔ e = 1 ∧ Squarefree m := by
  constructor
  · intro h
    refine ⟨?_, Squarefree.of_mul_right h⟩
    by_contra he1
    have hrr : r * r ∣ r ^ e := by rw [← pow_two]; exact pow_dvd_pow r (by omega)
    exact hr.one_lt.ne' (Nat.isUnit_iff.mp (h r (Dvd.dvd.mul_right hrr m)))
  · rintro ⟨rfl, hm⟩ y hy
    rw [pow_one] at hy
    by_cases hry : r ∣ y
    · obtain ⟨z, rfl⟩ := hry
      have h1 : r * (z * (r * z)) ∣ r * m := by rwa [Nat.mul_assoc] at hy
      exact absurd ((dvd_mul_of_dvd_right (dvd_mul_right r z) z).trans
        (Nat.dvd_of_mul_dvd_mul_left hr.pos h1)) hrm
    · have hc : Nat.Coprime y r :=
        Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr hry)
      exact hm y ((Nat.Coprime.mul_left hc hc).dvd_of_dvd_mul_left hy)

/-- A prime power `p ^ a`, `a ≥ 2`, other than `9` is at least `25`. -/
theorem pow_ge_25 {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 2 ≤ a)
    (h9 : ¬ (p = 3 ∧ a = 2)) : 25 ≤ p ^ a := by
  have h3 := hp.two_le
  by_cases hp3 : p = 3
  · subst hp3
    have ha3 : 3 ≤ a := by omega
    calc 25 ≤ 3 ^ 3 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
  · have hp5 : 5 ≤ p := by
      rcases (show p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h
      · exact absurd h hp3
      · exact absurd (h ▸ hp) (by decide)
      · exact h
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha

end Arith

/-! ### Two prime factors -/

section Two

variable (B : Bases)
include B

/-- **One exponent `1`**: `p ^ a q` (`a ≥ 2`). `W(3; P)`, `W(5; P)`, `W(7; 3 ^ a)`, seeds,
`INTRO(9)` on `D(q)`, or `D(q)` followed by `INTRO(p ^ a)`. -/
theorem pbase_one {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (ha : 2 ≤ a) : PBase (p ^ a * q) := by
  have hq3 := hq.two_le
  have hp3 := hp.two_le
  have hPo : Odd (p ^ a) := (odd_of_prime hp hp2).pow
  by_cases hq3' : q = 3
  · subst hq3'
    by_cases h75 : p ^ a * 3 = 75
    · rw [h75]; exact B.s75
    by_cases h147 : p ^ a * 3 = 147
    · rw [h147]; exact B.s147
    by_cases h375 : p ^ a * 3 = 375
    · rw [h375]; exact B.s375
    obtain ⟨I, -, -, hI, -⟩ := W_three hp hp2 (Ne.symm (Ne.symm hpq)) ha
      ⟨by omega, by omega, by omega⟩
    rw [Nat.mul_comm]; exact ⟨I, hI⟩
  by_cases hq5 : q = 5
  · subst hq5
    by_cases h45 : p ^ a * 5 = 45
    · rw [h45]; exact B.s45
    by_cases h135 : p ^ a * 5 = 135
    · rw [h135]; exact B.s135
    by_cases h245 : p ^ a * 5 = 245
    · rw [h245]; exact B.s245
    by_cases h405 : p ^ a * 5 = 405
    · rw [h405]; exact B.s405
    by_cases h1215 : p ^ a * 5 = 1215
    · rw [h1215]; exact B.s1215
    obtain ⟨I, -, -, hI, -⟩ := W_five hp hp2 hpq ha
      ⟨by omega, by omega, by omega, by omega, by omega⟩
    rw [Nat.mul_comm]; exact ⟨I, hI⟩
  have hq7 : 7 ≤ q := by
    rcases (show q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ 7 ≤ q by omega) with h | h | h | h | h
    · exact absurd h hq3'
    · exact absurd (h ▸ hq) (by decide)
    · exact absurd h hq5
    · exact absurd (h ▸ hq) (by decide)
    · exact h
  by_cases h73 : q = 7 ∧ p = 3
  · obtain ⟨rfl, rfl⟩ := h73
    rcases (show a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with h | h | h | h
    · subst h; exact B.s63
    · subst h; exact B.s189
    · subst h; exact B.s567
    · obtain ⟨I, -, -, hI⟩ := W_seven h
      rw [Nat.mul_comm]; exact ⟨I, hI⟩
  by_cases h9 : p = 3 ∧ a = 2
  · obtain ⟨rfl, rfl⟩ := h9
    have hq11 : 11 ≤ q := by
      rcases (show q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ 11 ≤ q by omega) with h | h | h | h | h
      · exact absurd ⟨h, rfl⟩ h73
      · exact absurd (h ▸ hq) (by decide)
      · exact absurd (h ▸ hq) (by decide)
      · exact absurd (h ▸ hq) (by decide)
      · exact h
    exact B.nine q hq hq11
  have h25 := pow_ge_25 hp hp2 ha h9
  exact peel_pow (pbase_prime hq hq7) (hq.odd_of_ne_two hq2) (by omega) hp hp2 (by omega)
    (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)) (by omega) (by omega) (by omega)
    (by omega)

/-- **Two prime factors, not square-free.** -/
theorem pbase_two {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 2 ≤ a ∨ 2 ≤ b) : PBase (p ^ a * q ^ b) := by
  by_cases h2 : 2 ≤ a ∧ 2 ≤ b
  · exact B.holes p q a b hp hq hp2 hq2 hpq h2.1 h2.2
  rcases hab with ha2 | hb2
  · obtain rfl : b = 1 := by omega
    rw [pow_one]; exact pbase_one B hp hq hp2 hq2 hpq ha2
  · obtain rfl : a = 1 := by omega
    rw [pow_one, Nat.mul_comm]; exact pbase_one B hq hp hq2 hp2 (Ne.symm hpq) hb2

/-- Two prime factors, `Nonempty` form from non-square-freeness. -/
theorem invP_two {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) (hsf : ¬ Squarefree (p ^ a * q ^ b)) :
    Nonempty (InvP (p ^ a * q ^ b)) := by
  have hab : 2 ≤ a ∨ 2 ≤ b := by
    by_contra h
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    refine hsf ((squarefree_pow_mul_iff hp le_rfl ?_).mpr ⟨rfl, ?_⟩)
    · exact not_dvd_prime_pow hp hq hpq
    · rw [pow_one]; exact hq.prime.squarefree
  obtain ⟨I, -⟩ := pbase_two B hp hq hp2 hq2 hpq ha hb hab
  exact ⟨I⟩

end Two

/-! ### Orders `3 ^ a 5 ^ b 7 ^ c` -/

section Small

theorem p3 : Nat.Prime 3 := Nat.prime_three
theorem p5 : Nat.Prime 5 := Nat.prime_five
theorem p7 : Nat.Prime 7 := by decide

/-- A product of distinct primes to exponents `≤ 1` is square-free. -/
theorem squarefree_357 {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    Squarefree (3 ^ a * 5 ^ b * 7 ^ c) := by
  have key : ∀ {r e m : ℕ}, r.Prime → e ≤ 1 → ¬ r ∣ m → Squarefree m → Squarefree (r ^ e * m) :=
    fun {r e m} hr he hrm hm => by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · rwa [pow_zero, one_mul]
      · exact (squarefree_pow_mul_iff hr le_rfl hrm).mpr ⟨rfl, hm⟩
  have h7 : Squarefree (7 ^ c) := by
    rw [← Nat.mul_one (7 ^ c)]; exact key p7 hc (by norm_num) squarefree_one
  have h57 : Squarefree (5 ^ b * 7 ^ c) := key p5 hb (not_dvd_prime_pow p5 p7 (by norm_num)) h7
  rw [Nat.mul_assoc]
  exact key p3 ha (not_dvd_mul p3 (not_dvd_prime_pow p3 p5 (by norm_num))
    (not_dvd_prime_pow p3 p7 (by norm_num))) h57

/-- **`n = 3 ^ a 5 ^ b 7 ^ c`**, not square-free, not a prime power. -/
theorem invP_357 (B : Bases) {a b c : ℕ} (hsf : ¬ Squarefree (3 ^ a * 5 ^ b * 7 ^ c))
    (hpp : ¬ IsPP (3 ^ a * 5 ^ b * 7 ^ c)) : Nonempty (InvP (3 ^ a * 5 ^ b * 7 ^ c)) := by
  have h35 : (3 : ℕ) ≠ 5 := by norm_num
  have h37 : (3 : ℕ) ≠ 7 := by norm_num
  have h57 : (5 : ℕ) ≠ 7 := by norm_num
  -- one exponent zero: two primes (or fewer)
  have two : ∀ {p q e f : ℕ}, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q →
      3 ^ a * 5 ^ b * 7 ^ c = p ^ e * q ^ f → Nonempty (InvP (3 ^ a * 5 ^ b * 7 ^ c)) := by
    intro p q e f hp hq hp2 hq2 hpq h
    rw [h] at hsf hpp ⊢
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      rcases Nat.eq_zero_or_pos f with hf | hf
      · subst hf
        exact absurd (by rw [pow_zero, pow_zero, one_mul]; exact squarefree_one) hsf
      · exact absurd ⟨q, f, hq, hf, by rw [pow_zero, one_mul]⟩ hpp
    rcases Nat.eq_zero_or_pos f with hf | hf
    · subst hf; exact absurd ⟨p, e, hp, he, by rw [pow_zero, mul_one]⟩ hpp
    exact invP_two B hp hq hp2 hq2 hpq he hf hsf
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; exact two (e := b) (f := c) p5 p7 (by norm_num) (by norm_num) h57 (by ring)
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; exact two (e := a) (f := c) p3 p7 (by norm_num) (by norm_num) h37 (by ring)
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; exact two (e := a) (f := b) p3 p5 (by norm_num) (by norm_num) h35 (by ring)
  have h3m : ∀ {x y : ℕ}, ¬ 7 ∣ 3 ^ x * 5 ^ y := fun h =>
    not_dvd_mul p7 (not_dvd_prime_pow p7 p3 (by norm_num)) (not_dvd_prime_pow p7 p5 (by norm_num)) h
  have hodd : ∀ x y : ℕ, Odd (3 ^ x * 5 ^ y) := fun x y =>
    (Odd.pow (by decide)).mul (Odd.pow (by decide))
  have hge : ∀ {x y : ℕ}, 1 ≤ x → 1 ≤ y → 15 ≤ 3 ^ x * 5 ^ y := fun {x y} hx hy =>
    Nat.mul_le_mul (Nat.le_self_pow (by omega) 3) (Nat.le_self_pow (by omega) 5)
  by_cases hc2 : 2 ≤ c
  · have h49 : 49 ≤ 7 ^ c := by
      calc 49 = 7 ^ 2 := by norm_num
        _ ≤ 7 ^ c := Nat.pow_le_pow_right (by norm_num) hc2
    by_cases hab : a = 1 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := hab
      by_cases hc' : c = 2
      · subst hc'; exact B.i735
      have h343 : 343 ≤ 7 ^ c := by
        calc 343 = 7 ^ 3 := by norm_num
          _ ≤ 7 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show 3 ^ 1 * 5 ^ 1 * 7 ^ c = 5 * (7 ^ c * 3) by ring]
      exact invP_fifteen p7 (by norm_num) (by norm_num) (by norm_num) hc2 (by omega)
    · have hm := pbase_two B p3 p5 (by norm_num) (by norm_num) h35 ha hb (by omega)
      obtain ⟨I, -⟩ := peel_pow (e := c) hm (hodd a b) (by have := hge ha hb; omega) p7
        (by norm_num) (by omega) h3m (by omega) (by omega) (by omega) (by omega)
      rw [show 3 ^ a * 5 ^ b * 7 ^ c = 7 ^ c * (3 ^ a * 5 ^ b) by ring]
      exact ⟨I⟩
  obtain rfl : c = 1 := by omega
  have h5m : ∀ {x : ℕ}, ¬ 5 ∣ 3 ^ x * 7 := fun h =>
    not_dvd_mul p5 (not_dvd_prime_pow p5 p3 (by norm_num)) (by norm_num) h
  by_cases hb2 : 2 ≤ b
  · have h25 : 25 ≤ 5 ^ b := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
    by_cases ha1 : a = 1
    · subst ha1
      rcases (show b = 2 ∨ b = 3 ∨ 4 ≤ b by omega) with h | h | h
      · subst h; exact B.i525
      · subst h; exact B.i2625
      · have h625 : 625 ≤ 5 ^ b := by
          calc 625 = 5 ^ 4 := by norm_num
            _ ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) h
        rw [show 3 ^ 1 * 5 ^ b * 7 ^ 1 = 7 * (3 * 5 ^ b) by ring]
        exact invP_twentyone p5 (by norm_num) (by norm_num) (by norm_num) hb2 (by omega)
          (by omega)
    · have hm := pbase_two B p3 p7 (by norm_num) (by norm_num) h37 ha (le_refl 1)
        (by omega)
      rw [pow_one] at hm
      have h21 : 21 ≤ 3 ^ a * 7 := by
        have := Nat.le_self_pow (show a ≠ 0 by omega) 3
        omega
      obtain ⟨I, -⟩ := peel_pow (e := b) hm ((Odd.pow (by decide)).mul (by decide)) (by omega) p5
        (by norm_num) (by omega) h5m (by omega) (by omega) (by omega) (by omega)
      rw [show 3 ^ a * 5 ^ b * 7 ^ 1 = 5 ^ b * (3 ^ a * 7) by ring]
      exact ⟨I⟩
  obtain rfl : b = 1 := by omega
  have ha2 : 2 ≤ a := by
    by_contra h
    exact hsf (squarefree_357 (by omega) le_rfl le_rfl)
  by_cases ha2' : a = 2
  · subst ha2'; exact B.i315
  have h27 : 27 ≤ 3 ^ a := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨I, -⟩ := peel_pow (e := a) B.s35 (by decide) (by norm_num) p3 (by norm_num) (by omega)
    (by norm_num) (by omega) (by omega) (by omega) (by omega)
  rw [show 3 ^ a * 5 ^ 1 * 7 ^ 1 = 3 ^ a * 35 by ring]
  exact ⟨I⟩

/-- If every prime factor of the odd number `n` is below `11`, then `n = 3 ^ a 5 ^ b 7 ^ c`. -/
theorem eq_357 {n : ℕ} (hn : Odd n) (h : ∀ r, r.Prime → r ∣ n → r < 11) :
    ∃ a b c, n = 3 ^ a * 5 ^ b * 7 ^ c := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  obtain ⟨a, m₁, h1, h31, -⟩ := exists_split hn0 p3
  have hm₁ : m₁ ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at h1; exact hn0 h1
  obtain ⟨b, m₂, h2, h52, -⟩ := exists_split hm₁ p5
  have hm₂ : m₂ ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at h2; exact hm₁ h2
  obtain ⟨c, m₃, h3, h73, -⟩ := exists_split hm₂ p7
  have hd3 : m₃ ∣ n := ⟨3 ^ a * 5 ^ b * 7 ^ c, by rw [h1, h2, h3]; ring⟩
  have hd2 : m₃ ∣ m₁ := ⟨5 ^ b * 7 ^ c, by rw [h2, h3]; ring⟩
  have hd1 : m₃ ∣ m₂ := ⟨7 ^ c, by rw [h3]; ring⟩
  have hm₃ : m₃ = 1 := by
    by_contra hne
    have hp := Nat.minFac_prime hne
    have hdv := Nat.minFac_dvd m₃
    have hlt := h _ hp (hdv.trans hd3)
    have key : ∀ r < 11, r.Prime → r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by decide
    rcases key _ hlt hp with h' | h' | h' | h' <;> rw [h'] at hdv
    · exact absurd (hdv.trans hd3) (fun h2 => by
        obtain ⟨t, ht⟩ := hn; obtain ⟨s, hs⟩ := h2; omega)
    · exact h31 (hdv.trans hd2)
    · exact h52 (hdv.trans hd1)
    · exact h73 hdv
  exact ⟨a, b, c, by rw [h1, h2, h3, hm₃, Nat.mul_one, Nat.mul_assoc]⟩

end Small

/-! ### Theorem R: the induction -/

/-- **Theorem R.** Every odd `n` that is neither square-free nor a prime power carries
`Inv_P(n)`. -/
theorem invP_main (B : Bases) : ∀ n, Odd n → ¬ Squarefree n → ¬ IsPP n → Nonempty (InvP n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hodd hsf hpp
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  by_cases hbig : ∃ r, r.Prime ∧ 11 ≤ r ∧ r ∣ n
  swap
  · obtain ⟨a, b, c, rfl⟩ := eq_357 hodd fun r hr hrn => by
      by_contra h; exact hbig ⟨r, hr, by omega, hrn⟩
    exact invP_357 B hsf hpp
  obtain ⟨r, hr, hr11, hrn⟩ := hbig
  obtain ⟨e, m, rfl, hrm, he⟩ := exists_split hn0 hr
  have he1 := he hrn
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
  have hm1 : m ≠ 1 := by rintro rfl; exact hpp ⟨r, e, hr, he1, by rw [Nat.mul_one]⟩
  have hmodd : Odd m := Nat.Odd.of_mul_right hodd
  have hle : r ≤ r ^ e := Nat.le_self_pow (by omega) r
  by_cases hmpp : IsPP m
  · obtain ⟨q, b, hq, hb, rfl⟩ := hmpp
    have hqr : r ≠ q := fun h => hrm (h ▸ dvd_pow_self r (by omega))
    have hq2 : q ≠ 2 := fun h => by
      subst h; obtain ⟨t, ht⟩ := hmodd
      have h2 : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
      rw [ht] at h2; omega
    exact invP_two B hr hq (by omega) hq2 hqr he1 hb hsf
  have hm5 : 5 ≤ m := by
    have hnp : ¬ m.Prime := fun h => hmpp ⟨m, 1, h, le_rfl, (pow_one m).symm⟩
    obtain ⟨t, ht⟩ := hmodd
    have : m ≠ 3 := fun h => hnp (h ▸ Nat.prime_three)
    omega
  have hlt : m < r ^ e * m := by
    have := Nat.mul_le_mul_right m (show 2 ≤ r ^ e by omega)
    omega
  have hpeel : ∀ I : InvP m, Nonempty (InvP (r ^ e * m)) := fun I => by
    obtain ⟨J, -⟩ := peel_big I hmodd hm5 hr hr11 he1 hrm
    exact ⟨J⟩
  by_cases hmsf : Squarefree m
  · have he2 : 2 ≤ e := by
      by_contra h
      exact hsf ((squarefree_pow_mul_iff hr he1 hrm).mpr ⟨by omega, hmsf⟩)
    have hne3 : ¬ r ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
    have h3 : 3 * r ^ e ≠ 75 ∧ 3 * r ^ e ≠ 147 ∧ 3 * r ^ e ≠ 375 := by
      have h121 : 121 ≤ r ^ e := by
        calc 121 = 11 ^ 2 := by norm_num
          _ ≤ r ^ 2 := Nat.pow_le_pow_left hr11 2
          _ ≤ r ^ e := Nat.pow_le_pow_right (by omega) he2
      refine ⟨by omega, by omega, fun h => ?_⟩
      have h5 : 5 ∣ r ^ e := ⟨25, by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq p5 hr).mp (p5.dvd_of_dvd_pow h5)
      omega
    by_cases h15 : m = 15
    · subst h15
      rw [show r ^ e * 15 = 5 * (r ^ e * 3) by ring]
      exact invP_fifteen hr (by omega) (by omega) (by omega) he2 h3.2.1
    by_cases h21 : m = 21
    · subst h21
      rw [show r ^ e * 21 = 7 * (3 * r ^ e) by ring]
      exact invP_twentyone hr (by omega) (by omega) (by omega) he2 h3.1 h3.2.2
    by_cases h33 : m = 33
    · subst h33
      have hr11' : r ≠ 11 := fun h => hrm (h ▸ ⟨3, rfl⟩)
      have hb := pbase_two B hr p3 (by omega) (by norm_num) (by omega) he1 le_rfl (Or.inl he2)
      rw [pow_one] at hb
      obtain ⟨I, -⟩ := hb
      have h11 : ¬ 11 ∣ r ^ e * 3 := not_dvd_mul (by decide)
        (not_dvd_prime_pow (by decide) hr (Ne.symm hr11')) (by norm_num)
      obtain ⟨J, -⟩ := peel_big (e := 1) I ((odd_of_prime hr (by omega)).pow.mul (by decide))
        (by omega) (by decide) le_rfl le_rfl h11
      rw [show r ^ e * 33 = 11 ^ 1 * (r ^ e * 3) by ring]
      exact ⟨J⟩
    have hnp : ¬ m.Prime := fun h => hmpp ⟨m, 1, h, le_rfl, (pow_one m).symm⟩
    obtain ⟨I⟩ := invSF_of_squarefree hmodd (by omega) hmsf hnp h15 h21 h33
    exact hpeel (invP_of_invSF I hm5 hmodd)
  · obtain ⟨I⟩ := ih m hlt hmodd hmsf hmpp
    exact hpeel I

/-! ### The classification -/

/-- **Classification from the base families.** For every odd `n ≥ 3`, `T_n` has a cyclic
Hamilton decomposition iff `n` is not a proper prime power and `n ∉ {15, 21}`. -/
theorem classify_of_bases (B : Bases) (n : ℕ) (hodd : Odd n) (hn : 3 ≤ n) :
    (∃ F, IsCyclicHamDecomp n F) ↔
      (¬ ∃ p k, p.Prime ∧ 2 ≤ k ∧ n = p ^ k) ∧ n ≠ 15 ∧ n ≠ 21 := by
  constructor
  · rintro hF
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
  · rintro ⟨hpp, h15, h21⟩
    by_cases hsf : Squarefree n
    · exact (cyclic_ham_decomp_squarefree_iff n hodd hn hsf).mpr ⟨h15, h21⟩
    have hpp' : ¬ IsPP n := by
      rintro ⟨p, k, hp, hk, rfl⟩
      rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
      · exact hsf (by rw [pow_one]; exact hp.prime.squarefree)
      · exact hpp ⟨p, k, hp, hk2, rfl⟩
    obtain ⟨I⟩ := invP_main B n hodd hsf hpp'
    exact I.decomp.exists_cyclicHamDecomp hodd hn

end AutoMath.OpenDiscovery.AllOdd
