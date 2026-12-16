import AutoMath.OpenDiscovery.SquareFree.Lifts

/-!
# Uniform copies of a block (Lemma C)

Let `B` be a good block of `T_m` (size `d = B.d`, `d ∣ m`, steps in `[1, k]`), and let `p` be
an odd prime with `p ∤ m`; write `h = (p - 1) / 2` and `S = ∑ r, B.step r`.

* The forward copy `fwdCopy B p c` (`0 ≤ c ≤ h`) has steps `B.step r + c * m`. Its projected
  dynamics on `ZMod d` is the same `d`-cycle `τ` as that of `B`, and its total is `S + d * c * m`.
* The backward copy `bwdCopy B p c` (`1 ≤ c ≤ h`) has steps `c * m - B.step (τ⁻¹ r)`. Its projected
  dynamics is `τ⁻¹`, and its total is `d * c * m - S`.

Since `gcd (S, m) = d`, the copy is good exactly when `p` does not divide `S / d + c * m`
(forward) or `c * m - S / d` (backward); as `0 < |c - c'| < p`, at most one forward and at most
one backward value of `c` is bad. The functions `badFwdC`, `badBwdC` select it (defaulting to `h`).

All copies of all blocks with pairwise disjoint step sets have pairwise disjoint steps, and they
avoid the lifts handed over to other blocks (`fwdCopy_step_ne_fwdLift`, …).

## Main results

* `fwdCopy_good_iff`, `bwdCopy_good_iff` — Lemma C(ii).
* `fwd_bad_unique`, `bwd_bad_unique` — at most one bad `c` in each orientation.
* `fwdCopy_good_of_ne`, `bwdCopy_good_of_ne` — every `c ≠ badFwdC B p` (resp. `badBwdC B p`) is
  good.
* `sum_fwdCopy`, `sum_bwdCopy`, `sum_step_lt` — the exact totals.
* `fwdCopy_step_inj`, `bwdCopy_step_inj`, `fwdCopy_step_ne_bwdCopy_step`, `fwdCopy_disjoint`,
  `bwdCopy_disjoint` — disjointness, and `mem_lifts_cases` — coverage of all lifts.
-/

namespace AutoMath.OpenDiscovery.SquareFree

open Finset

variable {m : ℕ}

/-- The forward copy of `B`: steps `B.step r + c * m`. -/
def fwdCopy (B : Block m) (p c : ℕ) : Block (p * m) where
  d := B.d
  dvd := Dvd.dvd.mul_left B.dvd p
  step r := B.step r + c * m

/-- The inverse of the projected dynamics `τ` of a block (a genuine inverse for good blocks). -/
noncomputable def tauInv (B : Block m) : ZMod B.d → ZMod B.d := Function.invFun B.tau

/-- The backward copy of `B`: steps `c * m - B.step (τ⁻¹ r)`. -/
noncomputable def bwdCopy (B : Block m) (p c : ℕ) : Block (p * m) where
  d := B.d
  dvd := Dvd.dvd.mul_left B.dvd p
  step r := c * m - B.step (tauInv B r)

/-! ### Elementary facts -/

theorem coprime_iff_of_add_eq_mul {a b k n : ℕ} (h : a + b = k * n) :
    Nat.Coprime a n ↔ Nat.Coprime b n := by
  have hneg : (a : ZMod n) = -(b : ZMod n) := by
    have h' := congrArg (Nat.cast : ℕ → ZMod n) h
    push_cast at h'
    rw [ZMod.natCast_self, mul_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, hneg, IsUnit.neg_iff]

/-- `gcd (d * t, p * m) = d` iff `p ∤ t`, when `t` is prime to `m / d`. -/
theorem gcd_mul_eq_iff {d t p : ℕ} (hp : p.Prime) (hd : 0 < d) (hdm : d ∣ m)
    (hcop : Nat.Coprime t (m / d)) : Nat.gcd (d * t) (p * m) = d ↔ ¬ p ∣ t := by
  obtain ⟨m', rfl⟩ := hdm
  rw [Nat.mul_div_cancel_left m' hd] at hcop
  rw [show p * (d * m') = d * (p * m') by ring, Nat.gcd_mul_left]
  have key : Nat.gcd t (p * m') = 1 ↔ ¬ p ∣ t := by
    change Nat.Coprime t (p * m') ↔ _
    rw [Nat.coprime_mul_iff_right, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    exact ⟨fun h => h.1, fun h => ⟨h, hcop⟩⟩
  rw [← key]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hd (h.trans (mul_one d).symm)
  · intro h
    rw [h, mul_one]

theorem eq_of_dvd_add_mul {p a b c₁ c₂ : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (ha : p ∣ a)
    (hb : p ∣ b) (hab : b = a + (c₂ - c₁) * m) (hle : c₁ ≤ c₂) (hc₂ : c₂ < p) : c₁ = c₂ := by
  have h := eq_zero_of_dvd_mul hp hpm ((Nat.dvd_add_right ha).mp (hab ▸ hb)) (by omega)
  omega

section Basic

variable (B : Block m) (p c : ℕ)

theorem fwdCopy_d : (fwdCopy B p c).d = B.d := rfl

theorem bwdCopy_d : (bwdCopy B p c).d = B.d := rfl

theorem fwdCopy_step (r : ZMod B.d) : (fwdCopy B p c).step r = fwdLift m (B.step r) c := rfl

theorem bwdCopy_step (r : ZMod B.d) :
    (bwdCopy B p c).step r = bwdLift m (B.step (tauInv B r)) c := rfl

theorem natCast_eq_zero_of_block : (m : ZMod B.d) = 0 :=
  (ZMod.natCast_eq_zero_iff m B.d).mpr B.dvd

theorem fwdCopy_tau_apply (r : ZMod B.d) : (fwdCopy B p c).tau r = B.tau r := by
  change r + ((B.step r + c * m : ℕ) : ZMod B.d) = r + ((B.step r : ℕ) : ZMod B.d)
  push_cast
  rw [natCast_eq_zero_of_block B, mul_zero, add_zero]

theorem fwdCopy_tau : (fwdCopy B p c).tau = B.tau := funext (fwdCopy_tau_apply B p c)

theorem sum_fwdCopy : ∑ r, (fwdCopy B p c).step r = ∑ r, B.step r + B.d * c * m := by
  change ∑ r : ZMod B.d, (B.step r + c * m) = _
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_assoc]

end Basic

/-! ### Good blocks -/

theorem d_pos (B : Block m) : 0 < B.d := Nat.pos_of_ne_zero (NeZero.ne _)

section Good

variable {B : Block m} (hB : B.Good)
include hB

theorem step_le (r : ZMod B.d) : 1 ≤ B.step r ∧ B.step r ≤ (m - 1) / 2 :=
  mem_Icc.mp (hB.mem r)

theorem tau_tauInv (r : ZMod B.d) : B.tau (tauInv B r) = r :=
  Function.rightInverse_invFun (Block.tau_surjective_of hB.orbit hB.ret) r

theorem tauInv_tau (r : ZMod B.d) : tauInv B (B.tau r) = r :=
  Function.leftInverse_invFun hB.tau_injective r

theorem tauInv_bijective : Function.Bijective (tauInv B) :=
  ⟨Function.LeftInverse.injective (tau_tauInv hB),
    Function.LeftInverse.surjective (tauInv_tau hB)⟩

theorem tauInv_ret : (tauInv B)^[B.d] 0 = 0 := by
  have h := Function.LeftInverse.iterate (tauInv_tau hB) B.d 0
  rwa [hB.ret] at h

theorem tauInv_orbit (r : ZMod B.d) : ∃ t < B.d, (tauInv B)^[t] 0 = r := by
  obtain ⟨t, ht, rfl⟩ := hB.orbit r
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · exact ⟨0, ht, rfl⟩
  · refine ⟨B.d - t, by omega, ?_⟩
    have h1 : B.tau^[B.d - t] (B.tau^[t] 0) = 0 := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht.le, hB.ret]
    calc (tauInv B)^[B.d - t] 0
        = (tauInv B)^[B.d - t] (B.tau^[B.d - t] (B.tau^[t] 0)) := by rw [h1]
      _ = B.tau^[t] 0 := Function.LeftInverse.iterate (tauInv_tau hB) _ _

theorem dvd_sum : B.d ∣ ∑ r, B.step r := by
  have h := Nat.gcd_dvd_left (∑ r, B.step r) m
  rwa [hB.gcd] at h

/-- `∑ B.step < d * m`, indeed `≤ d * k`. -/
theorem sum_step_le : ∑ r, B.step r ≤ B.d * ((m - 1) / 2) := by
  have h := sum_le_card_nsmul univ B.step ((m - 1) / 2) fun r _ => (step_le hB r).2
  rwa [card_univ, ZMod.card, smul_eq_mul] at h

theorem sum_step_lt (hm : Odd m) : ∑ r, B.step r < B.d * m := by
  have hm' := Nat.odd_iff.mp hm
  have h1 := sum_step_le hB
  have h2 := Nat.mul_lt_mul_of_pos_left (show (m - 1) / 2 < m by omega) (d_pos B)
  omega

theorem sum_div_lt (hm : Odd m) : (∑ r, B.step r) / B.d < m :=
  Nat.div_lt_of_lt_mul (sum_step_lt hB hm)

theorem coprime_sum_div : Nat.Coprime ((∑ r, B.step r) / B.d) (m / B.d) := by
  have hd := d_pos B
  obtain ⟨s, hs⟩ := dvd_sum hB
  obtain ⟨m', hm'⟩ := B.dvd
  have hg : Nat.gcd (B.d * s) (B.d * m') = B.d := by rw [← hs, ← hm']; exact hB.gcd
  rw [Nat.gcd_mul_left] at hg
  have hmd : m / B.d = m' := Nat.div_eq_of_eq_mul_left hd (hm'.trans (Nat.mul_comm _ _))
  rw [hs, Nat.mul_div_cancel_left s hd, hmd]
  exact Nat.eq_of_mul_eq_mul_left hd (hg.trans (mul_one _).symm)

variable (p c : ℕ)

theorem step_tauInv_le (hm : Odd m) (hc : 1 ≤ c) (r : ZMod B.d) :
    B.step (tauInv B r) ≤ c * m := by
  have hm' := Nat.odd_iff.mp hm
  have := (step_le hB (tauInv B r)).2
  have := Nat.le_mul_of_pos_left m hc
  omega

theorem bwdCopy_tau_apply (hm : Odd m) (hc : 1 ≤ c) (r : ZMod B.d) :
    (bwdCopy B p c).tau r = tauInv B r := by
  have h := tau_tauInv hB r
  unfold Block.tau at h
  change r + ((c * m - B.step (tauInv B r) : ℕ) : ZMod B.d) = tauInv B r
  rw [Nat.cast_sub (step_tauInv_le hB c hm hc r)]
  push_cast
  rw [natCast_eq_zero_of_block B, mul_zero, zero_sub, ← sub_eq_add_neg, eq_comm,
    eq_sub_iff_add_eq]
  exact h

theorem bwdCopy_tau (hm : Odd m) (hc : 1 ≤ c) : (bwdCopy B p c).tau = tauInv B :=
  funext (bwdCopy_tau_apply hB p c hm hc)

theorem sum_bwdCopy (hm : Odd m) (hc : 1 ≤ c) :
    ∑ r, (bwdCopy B p c).step r = B.d * c * m - ∑ r, B.step r := by
  have h1 : ∑ r, B.step (tauInv B r) = ∑ r, B.step r := (tauInv_bijective hB).sum_comp B.step
  have h2 : ∑ r : ZMod B.d, (c * m - B.step (tauInv B r)) + ∑ r, B.step (tauInv B r) =
      B.d * c * m := by
    rw [← sum_add_distrib,
      sum_congr rfl fun r _ => Nat.sub_add_cancel (step_tauInv_le hB c hm hc r), sum_const,
      card_univ, ZMod.card, smul_eq_mul, mul_assoc]
  change ∑ r : ZMod B.d, (c * m - B.step (tauInv B r)) = _
  omega

/-! ### Lemma C -/

/-- **Lemma C(ii), forward.** -/
theorem fwdCopy_good_iff (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (hc : c ≤ (p - 1) / 2) :
    (fwdCopy B p c).Good ↔ ¬ p ∣ (∑ r, B.step r) / B.d + c * m := by
  have hd := d_pos B
  have hS := dvd_sum hB
  have hpo := hp.odd_of_ne_two hp2
  have hgcd : Nat.gcd (∑ r, (fwdCopy B p c).step r) (p * m) = B.d ↔
      ¬ p ∣ (∑ r, B.step r) / B.d + c * m := by
    rw [sum_fwdCopy, show ∑ r, B.step r + B.d * c * m =
      B.d * ((∑ r, B.step r) / B.d + c * m) by rw [Nat.mul_add, Nat.mul_div_cancel' hS, mul_assoc]]
    refine gcd_mul_eq_iff hp hd B.dvd ?_
    have e : c * m = c * B.d * (m / B.d) := by rw [mul_assoc, Nat.mul_div_cancel' B.dvd]
    rw [e]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr (coprime_sum_div hB)
  refine ⟨fun hG => hgcd.mp hG.gcd, fun hbad => ⟨fun r => ?_, fun r r' h => ?_, fun r => ?_, ?_,
    hgcd.mpr hbad⟩⟩
  · obtain ⟨h1, h2⟩ := step_le hB r
    exact mem_Icc.mpr (fwdLift_mem hpo hm h1 h2 hc)
  · change B.step r + c * m = B.step r' + c * m at h
    exact hB.inj (by omega)
  · rw [fwdCopy_tau]
    exact hB.orbit r
  · rw [fwdCopy_tau]
    exact hB.ret

/-- **Lemma C(ii), backward.** -/
theorem bwdCopy_good_iff (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (hc1 : 1 ≤ c)
    (hc : c ≤ (p - 1) / 2) :
    (bwdCopy B p c).Good ↔ ¬ p ∣ c * m - (∑ r, B.step r) / B.d := by
  have hd := d_pos B
  have hS := dvd_sum hB
  have hpo := hp.odd_of_ne_two hp2
  have hlt := sum_div_lt hB hm
  have hcm := Nat.le_mul_of_pos_left m hc1
  have hgcd : Nat.gcd (∑ r, (bwdCopy B p c).step r) (p * m) = B.d ↔
      ¬ p ∣ c * m - (∑ r, B.step r) / B.d := by
    rw [sum_bwdCopy hB p c hm hc1, show B.d * c * m - ∑ r, B.step r =
      B.d * (c * m - (∑ r, B.step r) / B.d) by
        rw [Nat.mul_sub, Nat.mul_div_cancel' hS, mul_assoc]]
    refine gcd_mul_eq_iff hp hd B.dvd ?_
    refine (coprime_iff_of_add_eq_mul (k := c * B.d) ?_).mpr (coprime_sum_div hB)
    rw [Nat.sub_add_cancel (by omega), mul_assoc, Nat.mul_div_cancel' B.dvd]
  refine ⟨fun hG => hgcd.mp hG.gcd, fun hbad => ⟨fun r => ?_, fun r r' h => ?_, fun r => ?_, ?_,
    hgcd.mpr hbad⟩⟩
  · obtain ⟨h1, h2⟩ := step_le hB (tauInv B r)
    exact mem_Icc.mpr (bwdLift_mem hpo hm h1 h2 hc1 hc)
  · have hm' := Nat.odd_iff.mp hm
    obtain ⟨a1, a2⟩ := step_le hB (tauInv B r)
    obtain ⟨b1, b2⟩ := step_le hB (tauInv B r')
    have := (bwdLift_inj a1 (by omega) b1 (by omega) hc1 hc1 h).1
    exact (tauInv_bijective hB).1 (hB.inj this)
  · rw [bwdCopy_tau hB p c hm hc1]
    exact tauInv_orbit hB r
  · rw [bwdCopy_tau hB p c hm hc1]
    exact tauInv_ret hB

omit hB in
/-- At most one forward copy is bad. -/
theorem fwd_bad_unique (hp : p.Prime) (hpm : ¬ p ∣ m) {c₁ c₂ : ℕ} (hc₁ : c₁ < p) (hc₂ : c₂ < p)
    (h₁ : p ∣ (∑ r, B.step r) / B.d + c₁ * m) (h₂ : p ∣ (∑ r, B.step r) / B.d + c₂ * m) :
    c₁ = c₂ := by
  rcases le_total c₁ c₂ with hle | hle
  · refine eq_of_dvd_add_mul hp hpm h₁ h₂ ?_ hle hc₂
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hle]
  · refine (eq_of_dvd_add_mul hp hpm h₂ h₁ ?_ hle hc₁).symm
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hle]

/-- At most one backward copy is bad. -/
theorem bwd_bad_unique (hm : Odd m) (hp : p.Prime) (hpm : ¬ p ∣ m) {c₁ c₂ : ℕ} (hc₁1 : 1 ≤ c₁)
    (hc₂1 : 1 ≤ c₂) (hc₁ : c₁ < p) (hc₂ : c₂ < p)
    (h₁ : p ∣ c₁ * m - (∑ r, B.step r) / B.d) (h₂ : p ∣ c₂ * m - (∑ r, B.step r) / B.d) :
    c₁ = c₂ := by
  have hlt := sum_div_lt hB hm
  have key : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b * m - (∑ r, B.step r) / B.d =
      a * m - (∑ r, B.step r) / B.d + (b - a) * m := by
    intro a b ha hab
    have h1 := Nat.le_mul_of_pos_left m ha
    have h2 : a * m + (b - a) * m = b * m := by rw [← Nat.add_mul, Nat.add_sub_cancel' hab]
    omega
  rcases le_total c₁ c₂ with hle | hle
  · exact eq_of_dvd_add_mul hp hpm h₁ h₂ (key hc₁1 hle) hle hc₂
  · exact (eq_of_dvd_add_mul hp hpm h₂ h₁ (key hc₂1 hle) hle hc₁).symm

end Good

/-! ### The bad values of `c` -/

theorem exists_badFwd (B : Block m) (p : ℕ) :
    ∃ c, (c ≤ (p - 1) / 2 ∧ p ∣ (∑ r, B.step r) / B.d + c * m) ∨ c = (p - 1) / 2 :=
  ⟨_, Or.inr rfl⟩

theorem exists_badBwd (B : Block m) (p : ℕ) :
    ∃ c, (1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ p ∣ c * m - (∑ r, B.step r) / B.d) ∨ c = (p - 1) / 2 :=
  ⟨_, Or.inr rfl⟩

/-- The bad forward value `c ∈ [0, h]` (or `h` if there is none). -/
noncomputable def badFwdC (B : Block m) (p : ℕ) : ℕ := Nat.find (exists_badFwd B p)

/-- The bad backward value `c ∈ [1, h]` (or `h` if there is none). -/
noncomputable def badBwdC (B : Block m) (p : ℕ) : ℕ := Nat.find (exists_badBwd B p)

theorem badFwdC_le (B : Block m) (p : ℕ) : badFwdC B p ≤ (p - 1) / 2 :=
  Nat.find_min' _ (Or.inr rfl)

theorem badBwdC_le (B : Block m) (p : ℕ) : badBwdC B p ≤ (p - 1) / 2 :=
  Nat.find_min' _ (Or.inr rfl)

theorem one_le_badBwdC (B : Block m) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 1 ≤ badBwdC B p := by
  have := hp.two_le
  rcases Nat.find_spec (exists_badBwd B p) with ⟨h, -⟩ | h
  · exact h
  · change Nat.find (exists_badBwd B p) = _ at h
    unfold badBwdC
    omega

section Good

variable {B : Block m} (hB : B.Good) {p c : ℕ}
include hB

/-- Every forward copy other than `badFwdC B p` is good. -/
theorem fwdCopy_good_of_ne (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m)
    (hc : c ≤ (p - 1) / 2) (hne : c ≠ badFwdC B p) : (fwdCopy B p c).Good := by
  refine (fwdCopy_good_iff hB p c hm hp hp2 hc).mpr fun hbad => hne ?_
  have hmin : badFwdC B p ≤ c := Nat.find_min' _ (Or.inl ⟨hc, hbad⟩)
  have := hp.two_le
  rcases Nat.find_spec (exists_badFwd B p) with ⟨h0, hb0⟩ | h0
  · exact fwd_bad_unique (B := B) p hp hpm (by omega) (by omega) hbad hb0
  · change badFwdC B p = _ at h0
    omega

/-- Every backward copy other than `badBwdC B p` is good. -/
theorem bwdCopy_good_of_ne (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m)
    (hc1 : 1 ≤ c) (hc : c ≤ (p - 1) / 2) (hne : c ≠ badBwdC B p) : (bwdCopy B p c).Good := by
  refine (bwdCopy_good_iff hB p c hm hp hp2 hc1 hc).mpr fun hbad => hne ?_
  have hmin : badBwdC B p ≤ c := Nat.find_min' _ (Or.inl ⟨hc1, hc, hbad⟩)
  have := hp.two_le
  rcases Nat.find_spec (exists_badBwd B p) with ⟨h01, h0, hb0⟩ | h0
  · exact bwd_bad_unique hB p hm hp hpm hc1 h01 (by omega) (by omega) hbad hb0
  · change badBwdC B p = _ at h0
    omega

/-! ### Disjointness -/

theorem fwdCopy_step_ne_fwdLift (hm : Odd m) {y c' : ℕ} (hy : y ≤ (m - 1) / 2) (hne : c ≠ c')
    (r : ZMod B.d) : (fwdCopy B p c).step r ≠ fwdLift m y c' := by
  have hm' := Nat.odd_iff.mp hm
  have := (step_le hB r).2
  exact fun h => hne (fwdLift_inj (by omega) (by omega) h).2

theorem fwdCopy_step_ne_bwdLift (hm : Odd m) {y c' : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ (m - 1) / 2)
    (hc' : 1 ≤ c') (r : ZMod B.d) : (fwdCopy B p c).step r ≠ bwdLift m y c' :=
  fwdLift_ne_bwdLift hm (step_le hB r).2 hy1 hy hc'

theorem bwdCopy_step_ne_fwdLift (hm : Odd m) {y c' : ℕ} (hy : y ≤ (m - 1) / 2) (hc : 1 ≤ c)
    (r : ZMod B.d) : (bwdCopy B p c).step r ≠ fwdLift m y c' := fun h =>
  fwdLift_ne_bwdLift hm hy (step_le hB _).1 (step_le hB _).2 hc h.symm

theorem bwdCopy_step_ne_bwdLift (hm : Odd m) {y c' : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ (m - 1) / 2)
    (hc : 1 ≤ c) (hc' : 1 ≤ c') (hne : c ≠ c') (r : ZMod B.d) :
    (bwdCopy B p c).step r ≠ bwdLift m y c' := by
  have hm' := Nat.odd_iff.mp hm
  obtain ⟨a1, a2⟩ := step_le hB (tauInv B r)
  exact fun h => hne (bwdLift_inj a1 (by omega) hy1 (by omega) hc hc' h).2

theorem not_dvd_fwdCopy_step (hm : Odd m) (r : ZMod B.d) : ¬ m ∣ (fwdCopy B p c).step r := by
  have hm' := Nat.odd_iff.mp hm
  obtain ⟨a1, a2⟩ := step_le hB r
  exact not_dvd_fwdLift a1 (by omega) c

theorem not_dvd_bwdCopy_step (hm : Odd m) (hc : 1 ≤ c) (r : ZMod B.d) :
    ¬ m ∣ (bwdCopy B p c).step r := by
  have hm' := Nat.odd_iff.mp hm
  obtain ⟨a1, a2⟩ := step_le hB (tauInv B r)
  exact not_dvd_bwdLift a1 (by omega) hc

omit hB in
theorem fwdCopy_step_mem_lifts (hc : c ≤ (p - 1) / 2) (r : ZMod B.d) :
    (fwdCopy B p c).step r ∈ lifts m p (B.step r) :=
  mem_lifts.mpr (Or.inl ⟨c, hc, rfl⟩)

omit hB in
theorem bwdCopy_step_mem_lifts (hc1 : 1 ≤ c) (hc : c ≤ (p - 1) / 2) (r : ZMod B.d) :
    (bwdCopy B p c).step r ∈ lifts m p (B.step (tauInv B r)) :=
  mem_lifts.mpr (Or.inr ⟨c, hc1, hc, rfl⟩)

end Good

section TwoBlocks

variable {B₁ B₂ : Block m} (hB₁ : B₁.Good) (hB₂ : B₂.Good) {p c₁ c₂ : ℕ}
include hB₁ hB₂

theorem fwdCopy_step_inj (hm : Odd m) {r₁ : ZMod B₁.d} {r₂ : ZMod B₂.d}
    (h : (fwdCopy B₁ p c₁).step r₁ = (fwdCopy B₂ p c₂).step r₂) :
    B₁.step r₁ = B₂.step r₂ ∧ c₁ = c₂ := by
  have hm' := Nat.odd_iff.mp hm
  have := (step_le hB₁ r₁).2
  have := (step_le hB₂ r₂).2
  exact fwdLift_inj (by omega) (by omega) h

theorem bwdCopy_step_inj (hm : Odd m) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) {r₁ : ZMod B₁.d}
    {r₂ : ZMod B₂.d} (h : (bwdCopy B₁ p c₁).step r₁ = (bwdCopy B₂ p c₂).step r₂) :
    B₁.step (tauInv B₁ r₁) = B₂.step (tauInv B₂ r₂) ∧ c₁ = c₂ := by
  have hm' := Nat.odd_iff.mp hm
  obtain ⟨a1, a2⟩ := step_le hB₁ (tauInv B₁ r₁)
  obtain ⟨b1, b2⟩ := step_le hB₂ (tauInv B₂ r₂)
  exact bwdLift_inj a1 (by omega) b1 (by omega) hc₁ hc₂ h

theorem fwdCopy_step_ne_bwdCopy_step (hm : Odd m) (hc₂ : 1 ≤ c₂) (r₁ : ZMod B₁.d)
    (r₂ : ZMod B₂.d) : (fwdCopy B₁ p c₁).step r₁ ≠ (bwdCopy B₂ p c₂).step r₂ :=
  fwdLift_ne_bwdLift hm (step_le hB₁ r₁).2 (step_le hB₂ _).1 (step_le hB₂ _).2 hc₂

/-- Copies of blocks with disjoint step sets are disjoint (forward). -/
theorem fwdCopy_disjoint (hm : Odd m) (hdisj : ∀ r₁ r₂, B₁.step r₁ ≠ B₂.step r₂)
    (r₁ : ZMod B₁.d) (r₂ : ZMod B₂.d) : (fwdCopy B₁ p c₁).step r₁ ≠ (fwdCopy B₂ p c₂).step r₂ :=
  fun h => hdisj r₁ r₂ (fwdCopy_step_inj hB₁ hB₂ hm h).1

/-- Copies of blocks with disjoint step sets are disjoint (backward). -/
theorem bwdCopy_disjoint (hm : Odd m) (hdisj : ∀ r₁ r₂, B₁.step r₁ ≠ B₂.step r₂)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (r₁ : ZMod B₁.d) (r₂ : ZMod B₂.d) :
    (bwdCopy B₁ p c₁).step r₁ ≠ (bwdCopy B₂ p c₂).step r₂ :=
  fun h => hdisj _ _ (bwdCopy_step_inj hB₁ hB₂ hm hc₁ hc₂ h).1

end TwoBlocks

section OneBlock

variable {B : Block m} (hB : B.Good) {p c₁ c₂ : ℕ}
include hB

/-- Distinct forward copies of one block are disjoint, and each copy is injective. -/
theorem fwdCopy_step_inj_self (hm : Odd m) {r₁ r₂ : ZMod B.d}
    (h : (fwdCopy B p c₁).step r₁ = (fwdCopy B p c₂).step r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  obtain ⟨h1, h2⟩ := fwdCopy_step_inj hB hB hm h
  exact ⟨h2, hB.inj h1⟩

/-- Distinct backward copies of one block are disjoint, and each copy is injective. -/
theorem bwdCopy_step_inj_self (hm : Odd m) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) {r₁ r₂ : ZMod B.d}
    (h : (bwdCopy B p c₁).step r₁ = (bwdCopy B p c₂).step r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  obtain ⟨h1, h2⟩ := bwdCopy_step_inj hB hB hm hc₁ hc₂ h
  exact ⟨h2, (tauInv_bijective hB).1 (hB.inj h1)⟩

/-- **Coverage.** Every lift of a row `B.step r₀` is one of the two lifts `badFwdC`, `badBwdC`
(handed to the big block) or a step of a good copy of `B` with `c` not bad. -/
theorem mem_lifts_cases (r₀ : ZMod B.d) {x : ℕ} (hx : x ∈ lifts m p (B.step r₀)) :
    x = fwdLift m (B.step r₀) (badFwdC B p) ∨ x = bwdLift m (B.step r₀) (badBwdC B p) ∨
      (∃ c ≤ (p - 1) / 2, c ≠ badFwdC B p ∧ (fwdCopy B p c).step r₀ = x) ∨
      ∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ c ≠ badBwdC B p ∧ (bwdCopy B p c).step (B.tau r₀) = x := by
  rcases mem_lifts.mp hx with ⟨c, hc, rfl⟩ | ⟨c, hc1, hc, rfl⟩
  · by_cases hcb : c = badFwdC B p
    · exact Or.inl (by rw [hcb])
    · exact Or.inr (Or.inr (Or.inl ⟨c, hc, hcb, rfl⟩))
  · by_cases hcb : c = badBwdC B p
    · exact Or.inr (Or.inl (by rw [hcb]))
    · refine Or.inr (Or.inr (Or.inr ⟨c, hc1, hc, hcb, ?_⟩))
      rw [bwdCopy_step, tauInv_tau hB]

end OneBlock

end AutoMath.OpenDiscovery.SquareFree
