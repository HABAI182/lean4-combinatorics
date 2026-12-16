import AutoMath.OpenDiscovery.AllOdd.LiftsP
import AutoMath.OpenDiscovery.SquareFree.Intro

/-!
# The `G`-blocks of `INTRO(P)` for a prime power `P = p ^ a`

Let `n = P m` with `P = p ^ a` (`p` an odd prime, `a ≥ 1`, `p ∤ m`), `N = p ^ (a - 1)`,
`K = (P - 1) / 2` and `g = (N + 1) / 2`. `INTRO(P)` uses `g` blocks of size `m` (the `T3` walk on
`ZMod m` conjugated by `λ_i = ±2u`, with a selection of lifts) besides the M-block and the uniform
copies of the old blocks. This file proves the local facts on which the construction rests.

## Main results

* `gcd_mul_eq_iff_pow` — `gcd (d t, p ^ a m) = d ↔ p ∤ t` (for `t` prime to `m / d`).
* **Lemma L2** (`fwdCopyP_good_iff`, `bwdCopyP_good_iff`, `fwdCopyP_good`, `bwdCopyP_good`): the
  forward / backward copies of a good block of `T_m` are good in `T_{p^a m}` exactly for the copy
  indices outside the `N` bad indices `badFwdIdx`, `badBwdIdx` of Lemma L1.
* `GblkP_good` — a conjugated `T3` walk with an admissible selection `cc` is a good block of
  `T_{p^a m}` as soon as `p ∤ Σ / m`.
* **Linearity (L4)** (`sum_Lx_add`, `sum_div_add_sum_cc`, `sum_div_update`): `Σ_G / m` equals a
  constant depending only on `λ` plus `Σ_x cc x`; changing one index shifts it by the difference.
* **Pairing (L4)** (`dvd_add_of_major_minor`, `not_dvd_add_extra_fwd_iff`,
  `not_dvd_add_extra_bwd_iff`): a matched pair (forward and backward lift of one row, both divisible
  by `p`) contributes `γ + (-γ) ≡ 0 (mod p)`; a major index plus an extra index `c` contributes a
  non-zero residue iff the extra lift is not of the opposite (minor) class.
* **G-fix (L4)** (`exists_fix`, `exists_fix_family`, `GblkP_range_update`): one slot with two
  candidate indices in distinct classes mod `p` suffices to make a block good; done independently
  in every block of a family, the new steps lie in the old steps plus the chosen candidates.
* **Slot feasibility (L3)** (`L3_split`, `L3_row_u`, `L3_row_u2`, `L3_K_ge`, `L3_row_v`).
* **Lemma L4′** (`L4'_pool`) and the reservation lemma `exists_mem_sdiff_reserved`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### The gcd criterion for `P = p ^ a` -/

/-- `gcd (d t, p ^ a m) = d` iff `p ∤ t`, when `t` is prime to `m / d` and `a ≥ 1`. -/
theorem gcd_mul_eq_iff_pow {m d t p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hd : 0 < d) (hdm : d ∣ m)
    (hcop : Nat.Coprime t (m / d)) : Nat.gcd (d * t) (p ^ a * m) = d ↔ ¬ p ∣ t := by
  obtain ⟨m', rfl⟩ := hdm
  rw [Nat.mul_div_cancel_left m' hd] at hcop
  rw [show p ^ a * (d * m') = d * (p ^ a * m') by ring, Nat.gcd_mul_left]
  have key : Nat.gcd t (p ^ a * m') = 1 ↔ ¬ p ∣ t := by
    change Nat.Coprime t (p ^ a * m') ↔ _
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd hp]
    exact ⟨fun h => h.1, fun h => ⟨h, hcop⟩⟩
  rw [← key]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hd (h.trans (mul_one d).symm)
  · intro h
    rw [h, mul_one]

/-! ### Lemma L2: the uniform copies -/

section Copies

variable {m p a c : ℕ} {B : Block m} (hB : B.Good)
include hB

/-- **Lemma L2, forward.** The forward copy `c ≤ K` is good iff `p ∤ κ_B + c m`. -/
theorem fwdCopyP_good_iff (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hc : c ≤ (p ^ a - 1) / 2) :
    (fwdCopy B (p ^ a) c).Good ↔ ¬ p ∣ (∑ r, B.step r) / B.d + c * m := by
  have hd := d_pos B
  have hS := dvd_sum hB
  have hPo : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hgcd : Nat.gcd (∑ r, (fwdCopy B (p ^ a) c).step r) (p ^ a * m) = B.d ↔
      ¬ p ∣ (∑ r, B.step r) / B.d + c * m := by
    rw [sum_fwdCopy, show ∑ r, B.step r + B.d * c * m =
      B.d * ((∑ r, B.step r) / B.d + c * m) by rw [Nat.mul_add, Nat.mul_div_cancel' hS, mul_assoc]]
    refine gcd_mul_eq_iff_pow hp ha hd B.dvd ?_
    have e : c * m = c * B.d * (m / B.d) := by rw [mul_assoc, Nat.mul_div_cancel' B.dvd]
    rw [e]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr (coprime_sum_div hB)
  refine ⟨fun hG => hgcd.mp hG.gcd, fun hbad => ⟨fun r => ?_, fun r r' h => ?_, fun r => ?_, ?_,
    hgcd.mpr hbad⟩⟩
  · obtain ⟨h1, h2⟩ := step_le hB r
    exact mem_Icc.mpr (fwdLift_mem hPo hm h1 h2 hc)
  · change B.step r + c * m = B.step r' + c * m at h
    exact hB.inj (by omega)
  · rw [fwdCopy_tau]
    exact hB.orbit r
  · rw [fwdCopy_tau]
    exact hB.ret

/-- **Lemma L2, backward.** The backward copy `1 ≤ c ≤ K` is good iff `p ∤ c m - κ_B`. -/
theorem bwdCopyP_good_iff (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hc1 : 1 ≤ c)
    (hc : c ≤ (p ^ a - 1) / 2) :
    (bwdCopy B (p ^ a) c).Good ↔ ¬ p ∣ c * m - (∑ r, B.step r) / B.d := by
  have hd := d_pos B
  have hS := dvd_sum hB
  have hPo : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hlt := sum_div_lt hB hm
  have hcm := Nat.le_mul_of_pos_left m hc1
  have hgcd : Nat.gcd (∑ r, (bwdCopy B (p ^ a) c).step r) (p ^ a * m) = B.d ↔
      ¬ p ∣ c * m - (∑ r, B.step r) / B.d := by
    rw [sum_bwdCopy hB (p ^ a) c hm hc1, show B.d * c * m - ∑ r, B.step r =
      B.d * (c * m - (∑ r, B.step r) / B.d) by
        rw [Nat.mul_sub, Nat.mul_div_cancel' hS, mul_assoc]]
    refine gcd_mul_eq_iff_pow hp ha hd B.dvd ?_
    refine (coprime_iff_of_add_eq_mul (k := c * B.d) ?_).mpr (coprime_sum_div hB)
    rw [Nat.sub_add_cancel (by omega), mul_assoc, Nat.mul_div_cancel' B.dvd]
  refine ⟨fun hG => hgcd.mp hG.gcd, fun hbad => ⟨fun r => ?_, fun r r' h => ?_, fun r => ?_, ?_,
    hgcd.mpr hbad⟩⟩
  · obtain ⟨h1, h2⟩ := step_le hB (tauInv B r)
    exact mem_Icc.mpr (bwdLift_mem hPo hm h1 h2 hc1 hc)
  · have hm' := Nat.odd_iff.mp hm
    obtain ⟨a1, a2⟩ := step_le hB (tauInv B r)
    obtain ⟨b1, b2⟩ := step_le hB (tauInv B r')
    have := (bwdLift_inj a1 (by omega) b1 (by omega) hc1 hc1 h).1
    exact (tauInv_bijective hB).1 (hB.inj this)
  · rw [bwdCopy_tau hB (p ^ a) c hm hc1]
    exact tauInv_orbit hB r
  · rw [bwdCopy_tau hB (p ^ a) c hm hc1]
    exact tauInv_ret hB

/-- **Lemma L2, forward (index form).** A forward copy index outside the bad indices of Lemma L1
gives a good copy. -/
theorem fwdCopyP_good (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hc : c ≤ (p ^ a - 1) / 2) (hbad : c ∉ badFwdIdx m (p ^ a) p ((∑ r, B.step r) / B.d)) :
    (fwdCopy B (p ^ a) c).Good :=
  (fwdCopyP_good_iff hB hm hp hp2 ha hc).mpr fun h =>
    hbad (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)

/-- **Lemma L2, backward (index form).** -/
theorem bwdCopyP_good (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hc1 : 1 ≤ c)
    (hc : c ≤ (p ^ a - 1) / 2) (hbad : c ∉ badBwdIdx m (p ^ a) p ((∑ r, B.step r) / B.d)) :
    (bwdCopy B (p ^ a) c).Good :=
  (bwdCopyP_good_iff hB hm hp hp2 ha hc1 hc).mpr fun h =>
    hbad (mem_filter.mpr ⟨mem_Icc.mpr ⟨hc1, hc⟩, h⟩)

end Copies

/-! ### The `G`-blocks are good -/

section GBlock

variable {k p a lam : ℕ}

/-- **A `G`-block is good** in `T_{p^a m}` (`m = 2k + 1`) for an admissible selection `cc`
(valid indices, distinct indices on equal moves) with `p ∤ Σ / m`. -/
theorem GblkP_good (hk : 1 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ}
    (hval : ∀ x ≤ 2 * k, ValidC (p ^ a) (oriAt k lam x) (cc x))
    (hinj : ∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' → cc x ≠ cc x')
    (hgcd : ¬ p ∣ (∑ x ∈ range (2 * k + 1), Lx k lam cc x) / (2 * k + 1)) :
    (Gblk k (p ^ a) lam cc).Good := by
  have hPo : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hc : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ cc x := fun x hx => (hval x hx).2
  have hinv := ZMod.coe_mul_inv_eq_one lam hlam
  refine ⟨fun (r : ZMod (2 * k + 1)) => ?_, fun (r r' : ZMod (2 * k + 1)) h => ?_,
    fun r => ?_, ?_, ?_⟩
  · have hx : ((lam : ZMod (2 * k + 1))⁻¹ * r).val ≤ 2 * k :=
      Nat.le_of_lt_succ (ZMod.val_lt _)
    obtain ⟨a1, a2⟩ := rowAt_mem hk hlam hx
    exact mem_Icc.mpr (mem_Icc_of_mem_lifts hm hPo a1 a2 (Lx_mem_lifts (hval _ hx)))
  · change Lx k lam cc ((lam : ZMod (2 * k + 1))⁻¹ * r).val =
      Lx k lam cc ((lam : ZMod (2 * k + 1))⁻¹ * r').val at h
    set x := ((lam : ZMod (2 * k + 1))⁻¹ * r).val with hxdef
    set x' := ((lam : ZMod (2 * k + 1))⁻¹ * r').val with hx'def
    have hx : x ≤ 2 * k := Nat.le_of_lt_succ (ZMod.val_lt _)
    have hx' : x' ≤ 2 * k := Nat.le_of_lt_succ (ZMod.val_lt _)
    have hres : res k lam x = res k lam x' := by
      rw [← natCast_Lx hk hlam hx (hc x hx), ← natCast_Lx hk hlam hx' (hc x' hx'), h]
    have hmv := (res_eq_iff hk hlam hx hx').mp hres
    have hxx : x = x' := by
      by_contra hne
      refine hinj x hx x' hx' hne hmv ?_
      unfold Lx at h
      rw [rowAt_eq_of_res_eq hres, oriAt_eq_of_res_eq hres] at h
      obtain ⟨a1, a2⟩ := rowAt_mem hk hlam hx'
      exact (liftO_inj hm a1 a2 a1 a2 (by rw [← oriAt_eq_of_res_eq hres]; exact hc x hx)
        (hc x' hx') h).2.2
    have h2 : (lam : ZMod (2 * k + 1))⁻¹ * r = (lam : ZMod (2 * k + 1))⁻¹ * r' :=
      ZMod.val_injective _ hxx
    calc r = (lam : ZMod (2 * k + 1)) * ((lam : ZMod (2 * k + 1))⁻¹ * r) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = (lam : ZMod (2 * k + 1)) * ((lam : ZMod (2 * k + 1))⁻¹ * r') := by rw [h2]
      _ = r' := by rw [← mul_assoc, hinv, one_mul]
  · rw [Gblk_tau hk hlam hc]
    exact walk_orbit hk hlam r
  · rw [Gblk_tau hk hlam hc]
    exact walk_ret hk hlam
  · rw [Gblk_sum hlam]
    have hd := Gblk_dvd_sum hk hlam hc
    change Nat.gcd _ (p ^ a * (2 * k + 1)) = 2 * k + 1
    rw [← Nat.mul_div_cancel' hd]
    exact (gcd_mul_eq_iff_pow hp ha (by omega) dvd_rfl (by
      rw [Nat.div_self (by omega)]
      exact Nat.coprime_one_right _)).mpr hgcd

end GBlock

/-! ### Linearity of `Σ_G / m` in the selected indices (Lemma L4) -/

section Linear

variable {k lam : ℕ}

/-- The row of the `T3` point `x` if its orientation is forward, else `0`. -/
def fwdRow (k lam x : ℕ) : ℕ := if oriAt k lam x then rowAt k lam x else 0

/-- The row of the `T3` point `x` if its orientation is backward, else `0`. -/
def bwdRow (k lam x : ℕ) : ℕ := if oriAt k lam x then 0 else rowAt k lam x

theorem Lx_add_bwdRow (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ} {x : ℕ}
    (hx : x ≤ 2 * k) (hc : oriAt k lam x = false → 1 ≤ cc x) :
    Lx k lam cc x + bwdRow k lam x = fwdRow k lam x + (2 * k + 1) * cc x := by
  have hr := (rowAt_mem hk hlam hx).2
  unfold Lx fwdRow bwdRow
  cases ho : oriAt k lam x
  · have h1 := hc ho
    simp only [liftO_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [bwdLift_add (by omega) h1, mul_comm]
  · simp only [liftO_true, ↓reduceIte, add_zero, fwdLift]
    rw [mul_comm]

/-- **Linearity.** `Σ_x Lx + Σ_bwd rows = Σ_fwd rows + m Σ_x cc x`. -/
theorem sum_Lx_add (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ}
    (hc : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ cc x) :
    ∑ x ∈ range (2 * k + 1), Lx k lam cc x + ∑ x ∈ range (2 * k + 1), bwdRow k lam x =
      ∑ x ∈ range (2 * k + 1), fwdRow k lam x +
        (2 * k + 1) * ∑ x ∈ range (2 * k + 1), cc x := by
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hx' : x ≤ 2 * k := Nat.le_of_lt_succ (mem_range.mp hx)
  exact Lx_add_bwdRow hk hlam hx' (hc x hx')

/-- **Linearity (L4).** For two admissible selections, `Σ_G / m + Σ cc' = Σ_{G'} / m + Σ cc`:
`Σ_G / m` is a constant depending only on `λ` plus `Σ_x cc x`. -/
theorem sum_div_add_sum_cc (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {cc cc' : ℕ → ℕ}
    (hc : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ cc x)
    (hc' : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ cc' x) :
    (∑ x ∈ range (2 * k + 1), Lx k lam cc x) / (2 * k + 1) + ∑ x ∈ range (2 * k + 1), cc' x =
      (∑ x ∈ range (2 * k + 1), Lx k lam cc' x) / (2 * k + 1) +
        ∑ x ∈ range (2 * k + 1), cc x := by
  have e1 := sum_Lx_add hk hlam hc
  have e2 := sum_Lx_add hk hlam hc'
  obtain ⟨A, hA⟩ := Gblk_dvd_sum hk hlam hc
  obtain ⟨A', hA'⟩ := Gblk_dvd_sum hk hlam hc'
  rw [hA, Nat.mul_div_cancel_left _ (by omega), hA', Nat.mul_div_cancel_left _ (by omega)]
  rw [hA] at e1
  rw [hA'] at e2
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 2 * k + 1 by omega) ?_
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- **Changing one index (L4).** Replacing the index at the slot `x₀` by `c'` shifts `Σ_G / m`
by `c' - cc x₀`. -/
theorem sum_div_update (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ} {x₀ c' : ℕ}
    (hx₀ : x₀ ≤ 2 * k) (hc : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ cc x)
    (hc' : oriAt k lam x₀ = false → 1 ≤ c') :
    (∑ x ∈ range (2 * k + 1), Lx k lam (Function.update cc x₀ c') x) / (2 * k + 1) + cc x₀ =
      (∑ x ∈ range (2 * k + 1), Lx k lam cc x) / (2 * k + 1) + c' := by
  have hu : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ Function.update cc x₀ c' x := by
    intro x hx ho
    by_cases h : x = x₀
    · subst h
      rw [Function.update_self]
      exact hc' ho
    · rw [Function.update_of_ne h]
      exact hc x hx ho
  have e := sum_div_add_sum_cc hk hlam hc hu
  have hmem : x₀ ∈ range (2 * k + 1) := mem_range.mpr (by omega)
  have h1 : Function.update cc x₀ c' x₀ +
      ∑ x ∈ (range (2 * k + 1)).erase x₀, Function.update cc x₀ c' x =
      ∑ x ∈ range (2 * k + 1), Function.update cc x₀ c' x := add_sum_erase _ _ hmem
  have h2 : cc x₀ + ∑ x ∈ (range (2 * k + 1)).erase x₀, cc x = ∑ x ∈ range (2 * k + 1), cc x :=
    add_sum_erase _ _ hmem
  have h3 : ∑ x ∈ (range (2 * k + 1)).erase x₀, Function.update cc x₀ c' x =
      ∑ x ∈ (range (2 * k + 1)).erase x₀, cc x :=
    sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_erase hx) c' cc
  rw [Function.update_self] at h1
  omega

end Linear

/-! ### Matched pairs and extras (Lemma L4) -/

section Pairing

variable {m p y c₁ c₂ c : ℕ}

/-- **Matched pair.** If the forward lift `y + c₁ m` (a *major* index of class `γ`) and the
backward lift `c₂ m - y` (a *minor* index of class `-γ`) are both divisible by `p`, then
`p ∣ c₁ + c₂`: the pair contributes `γ + (-γ) ≡ 0 (mod p)` to `Σ_G / m`. -/
theorem dvd_add_of_major_minor (hp : p.Prime) (hpm : ¬ p ∣ m) (hy : y ≤ c₂ * m)
    (h₁ : p ∣ fwdLift m y c₁) (h₂ : p ∣ bwdLift m y c₂) : p ∣ c₁ + c₂ := by
  have hsum : fwdLift m y c₁ + bwdLift m y c₂ = (c₁ + c₂) * m := by
    unfold fwdLift bwdLift
    rw [Nat.add_mul]
    omega
  have h := dvd_add h₁ h₂
  rw [hsum] at h
  exact (hp.dvd_mul.mp h).resolve_right hpm

/-- **Extra of a forward-major unit.** If `y + c₁ m` is divisible by `p`, then the pair `(c₁, c)`
contributes a non-zero residue iff the backward lift `c m - y` is not divisible by `p`, i.e. iff
`c` is not of the minor class `-γ`. -/
theorem not_dvd_add_extra_fwd_iff (hp : p.Prime) (hpm : ¬ p ∣ m) (hy : y ≤ c * m)
    (h₁ : p ∣ fwdLift m y c₁) : ¬ p ∣ c₁ + c ↔ ¬ p ∣ bwdLift m y c := by
  refine not_congr ⟨fun h => ?_, dvd_add_of_major_minor hp hpm hy h₁⟩
  have hsum : fwdLift m y c₁ + bwdLift m y c = (c₁ + c) * m := by
    unfold fwdLift bwdLift
    rw [Nat.add_mul]
    omega
  have h' := Dvd.dvd.mul_right h m
  rw [← hsum] at h'
  exact (Nat.dvd_add_right h₁).mp h'

/-- **Extra of a backward-major unit.** If `c₁ m - y` is divisible by `p`, then `(c₁, c)`
contributes a non-zero residue iff the forward lift `y + c m` is not divisible by `p`. -/
theorem not_dvd_add_extra_bwd_iff (hp : p.Prime) (hpm : ¬ p ∣ m) (hy : y ≤ c₁ * m)
    (h₁ : p ∣ bwdLift m y c₁) : ¬ p ∣ c₁ + c ↔ ¬ p ∣ fwdLift m y c := by
  refine not_congr ⟨fun h => ?_, fun h => add_comm c c₁ ▸ dvd_add_of_major_minor hp hpm hy h h₁⟩
  have hsum : fwdLift m y c + bwdLift m y c₁ = (c₁ + c) * m := by
    unfold fwdLift bwdLift
    rw [Nat.add_mul]
    omega
  have h' := Dvd.dvd.mul_right h m
  rw [← hsum] at h'
  exact (Nat.dvd_add_left h₁).mp h'

/-- Two indices in distinct classes modulo `p` cannot both complete `A` to a multiple of `p`. -/
theorem not_dvd_of_two {A : ℕ} (hne : c₁ % p ≠ c₂ % p) : ¬ p ∣ A + c₁ ∨ ¬ p ∣ A + c₂ := by
  by_cases h1 : p ∣ A + c₁
  · refine Or.inr fun h2 => hne ?_
    have e : (A + c₁) % p = (A + c₂) % p := by
      rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]
    exact Nat.ModEq.add_left_cancel' A e
  · exact Or.inl h1

end Pairing

/-! ### The G-fix (Lemma L4) -/

section Fix

variable {k p a lam : ℕ}

theorem Lx_update_ne {cc : ℕ → ℕ} {x₀ c' x : ℕ} (h : x ≠ x₀) :
    Lx k lam (Function.update cc x₀ c') x = Lx k lam cc x := by
  unfold Lx
  rw [Function.update_of_ne h]

/-- The steps of the updated block: the old steps, except at the slot `x₀`. -/
theorem GblkP_range_update (hlam : Nat.Coprime lam (2 * k + 1)) {P : ℕ} {cc : ℕ → ℕ}
    {x₀ c' z : ℕ} (hz : z ∈ (Gblk k P lam (Function.update cc x₀ c')).range) :
    z ∈ (Gblk k P lam cc).range ∨
      z = liftO (2 * k + 1) (rowAt k lam x₀) (oriAt k lam x₀) c' := by
  obtain ⟨x, hx, rfl⟩ := (mem_Gblk_range hlam).mp hz
  by_cases h : x = x₀
  · subst h
    right
    unfold Lx
    rw [Function.update_self]
  · left
    rw [Lx_update_ne h]
    exact (mem_Gblk_range hlam).mpr ⟨x, hx, rfl⟩

/-- An update is admissible when the new index is valid and differs from the indices at the other
points with the same move. -/
theorem admissible_update {P : ℕ} {cc : ℕ → ℕ} {x₀ c' : ℕ}
    (hval : ∀ x ≤ 2 * k, ValidC P (oriAt k lam x) (cc x))
    (hinj : ∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' → cc x ≠ cc x')
    (hv' : ValidC P (oriAt k lam x₀) c')
    (hi' : ∀ x ≤ 2 * k, x ≠ x₀ → mv k x = mv k x₀ → cc x ≠ c') :
    (∀ x ≤ 2 * k, ValidC P (oriAt k lam x) (Function.update cc x₀ c' x)) ∧
      ∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' →
        Function.update cc x₀ c' x ≠ Function.update cc x₀ c' x' := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' hne hmv => ?_⟩
  · by_cases h : x = x₀
    · subst h
      rw [Function.update_self]
      exact hv'
    · rw [Function.update_of_ne h]
      exact hval x hx
  · by_cases h : x = x₀
    · subst h
      have h' : x' ≠ x := fun e => hne e.symm
      rw [Function.update_self, Function.update_of_ne h']
      exact (hi' x' hx' h' hmv.symm).symm
    · rw [Function.update_of_ne h]
      by_cases h' : x' = x₀
      · subst h'
        rw [Function.update_self]
        exact hi' x hx h hmv
      · rw [Function.update_of_ne h']
        exact hinj x hx x' hx' hne hmv

/-- **G-fix (L4).** Let `cc` be an admissible selection and `x₀` a slot with two admissible
candidate indices `c₁, c₂` in distinct classes modulo `p`. Then one of the two updated
selections gives a good block of `T_{p^a m}`. -/
theorem exists_fix (hk : 1 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ} {x₀ c₁ c₂ : ℕ} (hx₀ : x₀ ≤ 2 * k)
    (hval : ∀ x ≤ 2 * k, ValidC (p ^ a) (oriAt k lam x) (cc x))
    (hinj : ∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' → cc x ≠ cc x')
    (hv₁ : ValidC (p ^ a) (oriAt k lam x₀) c₁) (hv₂ : ValidC (p ^ a) (oriAt k lam x₀) c₂)
    (hi₁ : ∀ x ≤ 2 * k, x ≠ x₀ → mv k x = mv k x₀ → cc x ≠ c₁)
    (hi₂ : ∀ x ≤ 2 * k, x ≠ x₀ → mv k x = mv k x₀ → cc x ≠ c₂)
    (hcls : c₁ % p ≠ c₂ % p) :
    ∃ c' ∈ ({c₁, c₂} : Finset ℕ), (Gblk k (p ^ a) lam (Function.update cc x₀ c')).Good := by
  have hc : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ cc x := fun x hx => (hval x hx).2
  set S := (∑ x ∈ range (2 * k + 1), Lx k lam cc x) / (2 * k + 1)
  have key : ∀ c', ValidC (p ^ a) (oriAt k lam x₀) c' →
      (∀ x ≤ 2 * k, x ≠ x₀ → mv k x = mv k x₀ → cc x ≠ c') →
      ¬ p ∣ S + c' + (p - 1) * cc x₀ →
      (Gblk k (p ^ a) lam (Function.update cc x₀ c')).Good := by
    intro c' hv' hi' hnd
    obtain ⟨hval', hinj'⟩ := admissible_update hval hinj hv' hi'
    refine GblkP_good hk hp hp2 ha hlam hval' hinj' fun hd => hnd ?_
    have e := sum_div_update hk hlam hx₀ hc hv'.2
    have : S + c' + (p - 1) * cc x₀ =
        (∑ x ∈ range (2 * k + 1), Lx k lam (Function.update cc x₀ c') x) / (2 * k + 1) +
          p * cc x₀ := by
      have hp1 := hp.one_lt
      have hpq : p * cc x₀ = cc x₀ + (p - 1) * cc x₀ := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul, add_comm]
      omega
    rw [this]
    exact dvd_add hd (dvd_mul_right p _)
  rcases not_dvd_of_two (A := S + (p - 1) * cc x₀) hcls with h | h
  · exact ⟨c₁, mem_insert_self _ _, key c₁ hv₁ hi₁ (by rwa [add_right_comm])⟩
  · exact ⟨c₂, mem_insert_of_mem (mem_singleton_self _),
      key c₂ hv₂ hi₂ (by rwa [add_right_comm])⟩

/-- **G-fix for the whole family (L4).** For `g` blocks, each with its own scaling, admissible
selection, slot and two candidates in distinct classes mod `p`, all blocks can be fixed at once.
The new steps of block `i` are its old steps plus the lift of the chosen candidate. -/
theorem exists_fix_family {ι : Type*} (hk : 1 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (lam : ι → ℕ) (hlam : ∀ i, Nat.Coprime (lam i) (2 * k + 1)) (cc : ι → ℕ → ℕ)
    (x₀ c₁ c₂ : ι → ℕ) (hx₀ : ∀ i, x₀ i ≤ 2 * k)
    (hval : ∀ i, ∀ x ≤ 2 * k, ValidC (p ^ a) (oriAt k (lam i) x) (cc i x))
    (hinj : ∀ i, ∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' → cc i x ≠ cc i x')
    (hv₁ : ∀ i, ValidC (p ^ a) (oriAt k (lam i) (x₀ i)) (c₁ i))
    (hv₂ : ∀ i, ValidC (p ^ a) (oriAt k (lam i) (x₀ i)) (c₂ i))
    (hi₁ : ∀ i, ∀ x ≤ 2 * k, x ≠ x₀ i → mv k x = mv k (x₀ i) → cc i x ≠ c₁ i)
    (hi₂ : ∀ i, ∀ x ≤ 2 * k, x ≠ x₀ i → mv k x = mv k (x₀ i) → cc i x ≠ c₂ i)
    (hcls : ∀ i, c₁ i % p ≠ c₂ i % p) :
    ∃ c' : ι → ℕ, ∀ i, (c' i = c₁ i ∨ c' i = c₂ i) ∧
      (Gblk k (p ^ a) (lam i) (Function.update (cc i) (x₀ i) (c' i))).Good ∧
      ∀ z ∈ (Gblk k (p ^ a) (lam i) (Function.update (cc i) (x₀ i) (c' i))).range,
        z ∈ (Gblk k (p ^ a) (lam i) (cc i)).range ∨
          z = liftO (2 * k + 1) (rowAt k (lam i) (x₀ i)) (oriAt k (lam i) (x₀ i)) (c' i) := by
  have h : ∀ i, ∃ c' ∈ ({c₁ i, c₂ i} : Finset ℕ),
      (Gblk k (p ^ a) (lam i) (Function.update (cc i) (x₀ i) c')).Good := fun i =>
    exists_fix hk hp hp2 ha (hlam i) (hx₀ i) (hval i) (hinj i) (hv₁ i) (hv₂ i) (hi₁ i) (hi₂ i)
      (hcls i)
  choose c' hc' hG using h
  refine ⟨c', fun i => ⟨?_, hG i, fun z hz => GblkP_range_update (hlam i) hz⟩⟩
  rcases mem_insert.mp (hc' i) with h | h
  · exact Or.inl h
  · exact Or.inr (mem_singleton.mp h)

end Fix

/-! ### Slot feasibility (Lemma L3) -/

section Slots

variable {N g : ℕ}

/-- The `N` (odd) mandatory indices of a unit split into `g = (N + 1) / 2` major and
`g - 1 = (N - 1) / 2` minor ones; the `g - 1` matched pairs leave exactly one major index. -/
theorem L3_split (hN : Odd N) :
    (N + 1) / 2 + (N - 1) / 2 = N ∧ (N - 1) / 2 + 1 = (N + 1) / 2 := by
  obtain ⟨t, rfl⟩ := hN
  omega

/-- **Row `u`.** With `needP + needM ≤ N` mandatory slots and `gP = ⌈needP / 2⌉` blocks of the
`+` scaling (two `u`-slots each), both orientations have enough slots. -/
theorem L3_row_u {needP needM : ℕ} (hN : Odd N) (hneed : needP + needM ≤ N) :
    let gP := (needP + 1) / 2
    needP ≤ 2 * gP ∧ needM ≤ 2 * ((N + 1) / 2 - gP) ∧ gP ≤ (N + 1) / 2 := by
  obtain ⟨t, rfl⟩ := hN
  intro gP
  omega

/-- **Row `u₂`.** Under the Hall-type bounds, the `3g` slots of `u₂` hold its `N = 2g - 1`
mandatory lifts and leave at least `g + 1` extra slots, i.e. at least one per `G`-block. -/
theorem L3_row_u2 {gP gM MP MM : ℕ} (hg : gP + gM = g) (hN : N + 1 = 2 * g)
    (hM : MP + MM = N) (hPle : MP ≤ 2 * gP + gM) (hMle : MM ≤ gP + 2 * gM) :
    MP ≤ 2 * gP + gM ∧ MM ≤ gP + 2 * gM ∧ g + 1 ≤ 3 * g - (MP + MM) := by
  omega

/-- **The row-`v` budget.** For `P = p ^ a ∉ {3, 5, 7, 9}` (`p` an odd prime, `a ≥ 1`):
`K ≥ N + 4`. -/
theorem L3_K_ge {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (h3 : p ^ a ≠ 3)
    (h5 : p ^ a ≠ 5) (h7 : p ^ a ≠ 7) (h9 : p ^ a ≠ 9) :
    p ^ (a - 1) + 4 ≤ (p ^ a - 1) / 2 := by
  have hP : p ^ a = p * p ^ (a - 1) := pow_eq_mul_pow_pred ha
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have h4p : p ≠ 4 := fun h => by
    have := hp.eq_one_or_self_of_dvd 2 (by rw [h]; exact ⟨2, rfl⟩)
    omega
  have h9p : p ≠ 9 := fun h => by
    have := hp.eq_one_or_self_of_dvd 3 (by rw [h]; exact ⟨3, rfl⟩)
    omega
  -- the key inequality `(p - 2) N ≥ 9`
  suffices h : 9 + 2 * p ^ (a - 1) ≤ p * p ^ (a - 1) by omega
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · obtain rfl : a = 1 := by omega
    rw [pow_one] at h3 h5 h7
    change 9 + 2 * 1 ≤ p * 1
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  · have hNp : p ≤ p ^ (a - 1) :=
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    rcases Nat.lt_or_ge p 5 with hp5 | hp5
    · obtain rfl : p = 3 := by omega
      have hN9 : 9 ≤ 3 ^ (a - 1) := by
        rcases Nat.lt_or_ge a 3 with ha3 | ha3
        · obtain rfl : a = 2 := by omega
          exact (h9 rfl).elim
        · calc 9 = 3 ^ 2 := rfl
            _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have := Nat.mul_le_mul_right (p ^ (a - 1)) hp5
      omega

/-- **Row `v` (L3).** If the M-block uses `f` forward and `b` backward lifts of `v` with
`f, b ≤ (K + 3) / 2` and `K ≥ N + 4`, then at least `g` forward and `g` backward lifts of `v`
remain for the `G`-blocks. -/
theorem L3_row_v {K f b : ℕ} (hK : N + 4 ≤ K) (hf : f ≤ (K + 3) / 2) (hb : b ≤ (K + 3) / 2) :
    (N + 1) / 2 ≤ K + 1 - f ∧ (N + 1) / 2 ≤ K - b := by
  omega

end Slots

/-! ### Lemma L4′ (the pool of `u₂` is never empty) and the reservation -/

section Pool

/-- **Lemma L4′ (inequality).** The `p - 2` admissible classes contain at least
`(p - 2)(N - 1) / 2` indices; after at most `(N + 7) / 4` non-mandatory `u₂`-lifts and one
reserved value, at least one remains: `2 (p - 2)(N - 1) ≥ (N + 7) + 8`, for `p ≥ 5`, `N ≥ 5`, and
for `p = 3`, `N ≥ 27`. -/
theorem L4'_pool {p N : ℕ} (h : (5 ≤ p ∧ 5 ≤ N) ∨ (p = 3 ∧ 27 ≤ N)) :
    (N + 7) + 8 ≤ 2 * ((p - 2) * (N - 1)) := by
  rcases h with ⟨hp, hN⟩ | ⟨rfl, hN⟩
  · have := Nat.mul_le_mul_right (N - 1) (show 3 ≤ p - 2 by omega)
    omega
  · omega

/-- **L4′ for prime powers.** For `P = p ^ a` with `p ≥ 5`, `a ≥ 2`, or `p = 3`, `a ≥ 4`, the
pool inequality of Lemma L4′ holds with `N = p ^ (a - 1)`. -/
theorem L4'_pool_pow {p a : ℕ} (hp : 2 ≤ p)
    (h : (5 ≤ p ∧ 2 ≤ a) ∨ (p = 3 ∧ 4 ≤ a)) :
    (p ^ (a - 1) + 7) + 8 ≤ 2 * ((p - 2) * (p ^ (a - 1) - 1)) := by
  refine L4'_pool ?_
  rcases h with ⟨hp5, ha⟩ | ⟨rfl, ha⟩
  · refine Or.inl ⟨hp5, ?_⟩
    calc 5 ≤ p ^ 1 := by rw [pow_one]; exact hp5
      _ ≤ p ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  · refine Or.inr ⟨rfl, ?_⟩
    calc 27 = 3 ^ 3 := rfl
      _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Reservation.** If the admissible pool `A` is larger than the used values `U` plus the
reserved values `R`, an admissible value outside `U ∪ R` exists; the largest one is taken. -/
theorem exists_mem_sdiff_reserved {A U R : Finset ℕ} (h : U.card + R.card < A.card) :
    ∃ x ∈ A, x ∉ U ∧ x ∉ R ∧ ∀ y ∈ A, y ∉ U → y ∉ R → y ≤ x := by
  have hne : (A \ (U ∪ R)).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff (U ∪ R) A
    have := card_union_le U R
    omega
  refine ⟨(A \ (U ∪ R)).max' hne, ?_, ?_, ?_, fun y hyA hyU hyR => ?_⟩
  · exact (mem_sdiff.mp ((A \ (U ∪ R)).max'_mem hne)).1
  · exact fun h' => (mem_sdiff.mp ((A \ (U ∪ R)).max'_mem hne)).2 (mem_union_left _ h')
  · exact fun h' => (mem_sdiff.mp ((A \ (U ∪ R)).max'_mem hne)).2 (mem_union_right _ h')
  · exact (A \ (U ∪ R)).le_max' y (mem_sdiff.mpr ⟨hyA, fun h' =>
      (mem_union.mp h').elim hyU hyR⟩)

/-- The reserved anchor pair `{u', fold_n (2 u')}` has at most two elements, so a pool with
more than `|U| + 2` admissible values always has a value outside `U` and the reserved pair. -/
theorem exists_pool_avoiding_anchor {A U : Finset ℕ} {n u' : ℕ}
    (h : U.card + 2 < A.card) :
    ∃ x ∈ A, x ∉ U ∧ x ≠ u' ∧ x ≠ SquareFree.fold n (2 * u') := by
  have hR : ({u', SquareFree.fold n (2 * u')} : Finset ℕ).card ≤ 2 := card_le_two
  obtain ⟨x, hxA, hxU, hxR, -⟩ := exists_mem_sdiff_reserved (A := A) (U := U)
    (R := {u', SquareFree.fold n (2 * u')}) (by omega)
  refine ⟨x, hxA, hxU, fun h' => hxR ?_, fun h' => hxR ?_⟩
  · rw [h']
    exact mem_insert_self _ _
  · rw [h']
    exact mem_insert_of_mem (mem_singleton_self _)

end Pool

end AutoMath.OpenDiscovery.AllOdd
