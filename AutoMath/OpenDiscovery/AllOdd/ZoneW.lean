import AutoMath.OpenDiscovery.AllOdd.MBlockP
import AutoMath.OpenDiscovery.AllOdd.LiftsP

/-!
# Protected zones of the M-block in the bases `W(q; R)`, `q ∈ {3, 5, 7}`

In `W(q; R)` (`R` odd, `q ∤ R`) the M-block is the M-block of Theorem `M_P` on `ZMod R` for the
cofactor `m = q` and the row `v = 1` of `T_q`, so that `w = q⁻¹ ∈ ZMod R` and `W = w.val`. It
uses all multiples `q c` (`1 ≤ c ≤ K`) and `K + 1` lifts of the row `1`, i.e. integers
`≡ ±1 (mod q)`. This file shows that the M-block can be chosen so as to leave the small integers
needed later (anchor and spares) unused.

## Main results

* **Lemma Z3** (`zone_three`, odd `R ≥ 11`, `3 ∤ R`): with `C₃(R) = min 6 ⌊(R - 11) / 12⌋`, there
  is an M-block (template `T1`) leaving every row-1 lift `1 + 3c` (`0 ≤ c ≤ C₃(R)`) and `3c - 1`
  (`1 ≤ c ≤ C₃(R)`) unused. For `R ≥ 83`, `C₃(R) = 6`, so every `x ∈ [1, 19]` with `3 ∤ x` is
  unused (`zone_three_ge_83`). The two orientations (`oZ3A` for `R ≡ 5 (mod 6)`, `w = (R+1)/3`;
  `oZ3B` for `R ≡ 1 (mod 6)`, `w = (2R+1)/3`) are threshold instances of the rule
  `orient_protect`: they orient the free extras so that `f = ⌊K / 2⌋` and every forward / backward
  lift index used is `> C₃(R)`.
* **Lemma Z5** (`zone_five`, odd `R ≥ 17`, `5 ∤ R`): let `j = (5W - 1) / R` (`zone_five_j`:
  `j = 4, 2, 3, 1` for `R ≡ 1, 2, 3, 4 (mod 5)`). For `j ∈ {2, 4}` (i.e. `R ≡ 1, 2 (mod 5)`) the
  M-block of Theorem `M_P` leaves `x = 1` unused; for `j ∈ {1, 3}` (`R ≡ 3, 4 (mod 5)`) it leaves
  `x = 4` unused. All lifts of the row `2` of `T_5` (in particular `2` and `8`) are unused.
* **Lemma Z7** (`zone_seven`, odd `R ≥ 11`, `7 ∤ R`): the M-block leaves every lift of the rows
  `2` and `3` of `T_7` unused; in particular `2`, `4` and `5`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### Generic facts -/

/-- If `m W ≡ 1 (mod R)` and `W < R` then `(1 · m⁻¹).val = W` in `ZMod R`. -/
theorem val_inv_of_mul_eq {R m W j : ℕ} [NeZero R] (hcop : Nat.Coprime m R) (hW : W < R)
    (h : m * W = j * R + 1) : (((1 : ℕ) : ZMod R) * (m : ZMod R)⁻¹).val = W := by
  have h1 : (W : ZMod R) * m = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod R) h
    push_cast at this
    rw [ZMod.natCast_self, mul_zero, zero_add] at this
    rw [mul_comm]
    exact this
  rw [Nat.cast_one, ← (mul_eq_iff_eq_mul_inv hcop _ _).mp h1, ZMod.val_natCast,
    Nat.mod_eq_of_lt hW]

namespace IsMBlock

variable {m P v : ℕ} {B : Block (P * m)} {Sf Sb : Finset ℕ}

/-- The arc lengths of an M-block fold to `0` or to `v` modulo `m`. -/
theorem fold_of_mem_range (hB : IsMBlock m P v B Sf Sb) (hm : Odd m) (hv1 : 1 ≤ v)
    (hvk : v ≤ (m - 1) / 2) {x : ℕ} (hx : x ∈ B.range) :
    SquareFree.fold m x = 0 ∨ SquareFree.fold m x = v := by
  rcases hB.mem_range_cases hx with ⟨c, -, -, rfl⟩ | hl
  · left
    unfold SquareFree.fold
    rw [Nat.mul_mod_left]
    omega
  · exact Or.inr (fold_of_mem_lifts hm hv1 hvk hl)

/-- An M-block on the row `v` uses no lift of any other row. -/
theorem not_mem_of_mem_lifts (hB : IsMBlock m P v B Sf Sb) (hm : Odd m) (hv1 : 1 ≤ v)
    (hvk : v ≤ (m - 1) / 2) {y : ℕ} (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) (hyv : y ≠ v) {x : ℕ}
    (hx : x ∈ lifts m P y) : x ∉ B.range := by
  intro hxB
  have := fold_of_mem_lifts hm hy1 hyk hx
  rcases hB.fold_of_mem_range hm hv1 hvk hxB with h | h <;> omega

end IsMBlock

section Protect

variable {h m v W : ℕ} {M : ℕ → ℤ} {des o : ℕ → Prop} [DecidablePred des] [DecidablePred o]
  {B : Block ((2 * h + 1) * m)} {Sf Sb : Finset ℕ}

/-- A forward lift whose index is assigned to no forward extra is unused. -/
theorem fwdLift_not_mem_of_orient (hB : IsMBlock m (2 * h + 1) v B (fwdIdx h W M des o) Sb)
    (hm : Odd m) (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) {c : ℕ}
    (hc : ∀ t ≤ 2 * h, ¬ des t → o t → cF h W (M t) ≠ c) : fwdLift m v c ∉ B.range := by
  rw [hB.fwdLift_mem_range_iff hm hv1 hvk]
  intro hmem
  obtain ⟨t, ht, e⟩ := mem_image.mp hmem
  rw [mem_filter, mem_range] at ht
  exact hc t (by omega) ht.2.1 ht.2.2 e

/-- A backward lift whose index is assigned to no backward extra is unused. -/
theorem bwdLift_not_mem_of_orient (hB : IsMBlock m (2 * h + 1) v B Sf (bwdIdx h W M des o))
    (hm : Odd m) (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) {c : ℕ} (hc1 : 1 ≤ c)
    (hc : ∀ t ≤ 2 * h, ¬ des t → ¬ o t → cB h W (M t) ≠ c) : bwdLift m v c ∉ B.range := by
  rw [hB.bwdLift_mem_range_iff hm hv1 hvk hc1]
  intro hmem
  obtain ⟨t, ht, e⟩ := mem_image.mp hmem
  rw [mem_filter, mem_range] at ht
  exact hc t (by omega) ht.2.1 ht.2.2 e

end Protect

/-! ### Lemma Z3: the orientations -/

/-- The protected index bound `C₃(R) = min 6 ⌊(R - 11) / 12⌋`. -/
def C3 (R : ℕ) : ℕ := min 6 ((R - 11) / 12)

theorem C3_eq_six {R : ℕ} (hR : 83 ≤ R) : C3 R = 6 := by
  unfold C3
  omega

/-- Case A (`R ≡ 5 (mod 6)`): the extra `μ = K` and the negative extras `-j` with
`j ≥ K + 1 - ⌊K / 2⌋` are forward; `μ = 1` and the other negative extras are backward. -/
def oZ3A (h t : ℕ) : Prop :=
  t = h ∨ (t < h ∧ t % 2 = 1 ∧ (h + 1 - h / 2) + t ≤ h) ∨
    (h < t ∧ t < 2 * h ∧ t % 2 = 0 ∧ h + (h + 1 - h / 2) ≤ t)

instance (h : ℕ) : DecidablePred (oZ3A h) := fun _ => by unfold oZ3A; infer_instance

/-- Case B (`R ≡ 1 (mod 6)`): the extra `μ = 1` and the negative extras `-j` with
`j ≤ ⌊K / 2⌋ - 1` are forward; `μ = K` and the other negative extras are backward. -/
def oZ3B (h t : ℕ) : Prop :=
  t = 2 * h ∨ (t < h ∧ t % 2 = 1 ∧ h ≤ t + (h / 2 - 1)) ∨
    (h < t ∧ t < 2 * h ∧ t % 2 = 0 ∧ t ≤ h + (h / 2 - 1))

instance (h : ℕ) : DecidablePred (oZ3B h) := fun _ => by unfold oZ3B; infer_instance

/-- Distinct extras of `T1` have distinct moves. -/
theorem T1_extras_inj {h t t' : ℕ} (hh : 2 ≤ h) (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (hd : ¬ T1des h t) (hd' : ¬ T1des h t') (hne : t ≠ t') (e : T1M h t = T1M h t') : False := by
  have h1 := T1M_spec (h := h) (t := t) (by omega)
  have h2 := T1M_spec (h := h) (t := t') (by omega)
  unfold T1des at hd hd'
  omega

section ZoneThreeA

variable {h W t : ℕ}

theorem Z3A_fwd (hh : 5 ≤ h) (hW : 3 * W = 2 * h + 2) (ht : t ≤ 2 * h) (_hd : ¬ T1des h t)
    (ho : oZ3A h t) : FA h W (T1M h t) := by
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at _hd; unfold oZ3A at ho; unfold FA; omega

theorem Z3A_bwd (hh : 5 ≤ h) (hW : 3 * W = 2 * h + 2) (ht : t ≤ 2 * h) (hd : ¬ T1des h t)
    (ho : ¬ oZ3A h t) : BA h W (T1M h t) := by
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at hd; unfold oZ3A at ho; unfold BA; omega

theorem Z3A_card (hh : 5 ≤ h) :
    ((range (2 * h + 1)).filter (fun t => ¬ T1des h t ∧ oZ3A h t)).card = h / 2 := by
  rw [card_filter_range_of_step (fun n => ind h n + cntO 0 (h / 2) n +
      cntE (h + (h + 1 - h / 2)) (2 * h) n) _ (by unfold ind cntO cntE; omega)]
  · unfold ind cntO cntE; omega
  · intro n hn
    have := ind_step h n
    have := cntO_step 0 (h / 2) n
    have := cntE_step (h + (h + 1 - h / 2)) (2 * h) n
    unfold T1des oZ3A
    constructor <;> intro hP <;> omega

theorem Z3A_orient (hh : 5 ≤ h) (hW : 3 * W = 2 * h + 2) :
    OrientValid h W (T1M h) (T1des h) (oZ3A h) (h / 2) where
  fwd _ ht hd ho := Z3A_fwd hh hW ht hd ho
  bwd _ ht hd ho := Z3A_bwd hh hW ht hd ho
  dup _ ht _ ht' hd hd' hne e := (T1_extras_inj (by omega) ht ht' hd hd' hne e).elim
  card := Z3A_card hh
  bal := by omega
  left := by omega

/-- Case A: every forward lift index used exceeds `C`. -/
theorem Z3A_cF {C : ℕ} (hh : 5 ≤ h) (hW : 3 * W = 2 * h + 2) (hC : 12 * C + 11 ≤ 2 * h + 1)
    (ht : t ≤ 2 * h) (hd : ¬ T1des h t) (ho : oZ3A h t) : C < cF h W (T1M h t) := by
  have := cF_spec (Z3A_fwd hh hW ht hd ho)
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at hd; unfold oZ3A at ho; omega

/-- Case A: every backward lift index used exceeds `C`. -/
theorem Z3A_cB {C : ℕ} (hh : 5 ≤ h) (hW : 3 * W = 2 * h + 2) (hC : 12 * C + 11 ≤ 2 * h + 1)
    (ht : t ≤ 2 * h) (hd : ¬ T1des h t) (ho : ¬ oZ3A h t) : C < cB h W (T1M h t) := by
  have := cB_spec (Z3A_bwd hh hW ht hd ho)
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at hd; unfold oZ3A at ho; omega

end ZoneThreeA

section ZoneThreeB

variable {h W t : ℕ}

theorem Z3B_fwd (hh : 6 ≤ h) (hW : 3 * W = 4 * h + 3) (ht : t ≤ 2 * h) (_hd : ¬ T1des h t)
    (ho : oZ3B h t) : FA h W (T1M h t) := by
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at _hd; unfold oZ3B at ho; unfold FA; omega

theorem Z3B_bwd (hh : 6 ≤ h) (hW : 3 * W = 4 * h + 3) (ht : t ≤ 2 * h) (hd : ¬ T1des h t)
    (ho : ¬ oZ3B h t) : BA h W (T1M h t) := by
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at hd; unfold oZ3B at ho; unfold BA; omega

theorem Z3B_card (hh : 6 ≤ h) :
    ((range (2 * h + 1)).filter (fun t => ¬ T1des h t ∧ oZ3B h t)).card = h / 2 := by
  rw [card_filter_range_of_step (fun n => ind (2 * h) n + cntO (h - (h / 2 - 1)) h n +
      cntE (h + 1) (h + (h / 2 - 1) + 1) n) _ (by unfold ind cntO cntE; omega)]
  · unfold ind cntO cntE; omega
  · intro n hn
    have := ind_step (2 * h) n
    have := cntO_step (h - (h / 2 - 1)) h n
    have := cntE_step (h + 1) (h + (h / 2 - 1) + 1) n
    unfold T1des oZ3B
    constructor <;> intro hP <;> omega

theorem Z3B_orient (hh : 6 ≤ h) (hW : 3 * W = 4 * h + 3) :
    OrientValid h W (T1M h) (T1des h) (oZ3B h) (h / 2) where
  fwd _ ht hd ho := Z3B_fwd hh hW ht hd ho
  bwd _ ht hd ho := Z3B_bwd hh hW ht hd ho
  dup _ ht _ ht' hd hd' hne e := (T1_extras_inj (by omega) ht ht' hd hd' hne e).elim
  card := Z3B_card hh
  bal := by omega
  left := by omega

/-- Case B: every forward lift index used exceeds `C`. -/
theorem Z3B_cF {C : ℕ} (hh : 6 ≤ h) (hW : 3 * W = 4 * h + 3) (hC : 12 * C + 11 ≤ 2 * h + 1)
    (ht : t ≤ 2 * h) (hd : ¬ T1des h t) (ho : oZ3B h t) : C < cF h W (T1M h t) := by
  have := cF_spec (Z3B_fwd hh hW ht hd ho)
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at hd; unfold oZ3B at ho; omega

/-- Case B: every backward lift index used exceeds `C`. -/
theorem Z3B_cB {C : ℕ} (hh : 6 ≤ h) (hW : 3 * W = 4 * h + 3) (hC : 12 * C + 11 ≤ 2 * h + 1)
    (ht : t ≤ 2 * h) (hd : ¬ T1des h t) (ho : ¬ oZ3B h t) : C < cB h W (T1M h t) := by
  have := cB_spec (Z3B_bwd hh hW ht hd ho)
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at hd; unfold oZ3B at ho; omega

end ZoneThreeB

/-! ### Lemma Z3 -/

/-- **Lemma Z3 (`W(3; R)`).** For odd `R ≥ 11` with `3 ∤ R` there is an M-block for `m = 3`,
`v = 1` on `ZMod R` (template `T1`) leaving every row-1 lift `1 + 3c` (`c ≤ C₃(R)`) and `3c - 1`
(`1 ≤ c ≤ C₃(R)`) unused. -/
theorem zone_three (R : ℕ) (hR : Odd R) (hR11 : 11 ≤ R) (h3 : ¬ 3 ∣ R) :
    ∃ (B : Block (R * 3)) (Sf Sb : Finset ℕ), IsMBlock 3 R 1 B Sf Sb ∧
      (∀ c ≤ C3 R, fwdLift 3 1 c ∉ B.range) ∧
      (∀ c, 1 ≤ c → c ≤ C3 R → bwdLift 3 1 c ∉ B.range) := by
  obtain ⟨h, rfl⟩ := hR
  have hcop : Nat.Coprime 3 (2 * h + 1) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
  have hm : Odd 3 := ⟨1, rfl⟩
  have hC : 12 * C3 (2 * h + 1) + 11 ≤ 2 * h + 1 := by unfold C3; omega
  generalize C3 (2 * h + 1) = C at hC ⊢
  rcases (show h % 3 = 2 ∨ h % 3 = 0 by omega) with hA | hB'
  · -- Case A: `R ≡ 5 (mod 6)`, `w = (R + 1) / 3`
    have hW : 3 * ((2 * h + 2) / 3) = 2 * h + 2 := by omega
    obtain ⟨B, hB, -, -⟩ := exists_mBlockP_of_orient (v := 1) hcop hm le_rfl (by decide)
      (Nat.coprime_one_left 3) (val_inv_of_mul_eq (j := 1) hcop (by omega) (by omega))
      (T1_valid (by omega)) (Z3A_orient (by omega) hW)
    refine ⟨B, _, _, hB, fun c hc => ?_, fun c hc1 hc => ?_⟩
    · refine fwdLift_not_mem_of_orient hB hm le_rfl (by decide) fun t ht hd ho => ?_
      have := Z3A_cF (by omega) hW hC ht hd ho
      omega
    · refine bwdLift_not_mem_of_orient hB hm le_rfl (by decide) hc1 fun t ht hd ho => ?_
      have := Z3A_cB (by omega) hW hC ht hd ho
      omega
  · -- Case B: `R ≡ 1 (mod 6)`, `w = (2R + 1) / 3`
    have hW : 3 * ((4 * h + 3) / 3) = 4 * h + 3 := by omega
    obtain ⟨B, hB, -, -⟩ := exists_mBlockP_of_orient (v := 1) hcop hm le_rfl (by decide)
      (Nat.coprime_one_left 3) (val_inv_of_mul_eq (j := 2) hcop (by omega) (by omega))
      (T1_valid (by omega)) (Z3B_orient (by omega) hW)
    refine ⟨B, _, _, hB, fun c hc => ?_, fun c hc1 hc => ?_⟩
    · refine fwdLift_not_mem_of_orient hB hm le_rfl (by decide) fun t ht hd ho => ?_
      have := Z3B_cF (by omega) hW hC ht hd ho
      omega
    · refine bwdLift_not_mem_of_orient hB hm le_rfl (by decide) hc1 fun t ht hd ho => ?_
      have := Z3B_cB (by omega) hW hC ht hd ho
      omega

/-- **Lemma Z3, `R ≥ 83`.** Every `x ∈ [1, 19]` with `3 ∤ x` is unused by the M-block. -/
theorem zone_three_ge_83 (R : ℕ) (hR : Odd R) (hR83 : 83 ≤ R) (h3 : ¬ 3 ∣ R) :
    ∃ (B : Block (R * 3)) (Sf Sb : Finset ℕ), IsMBlock 3 R 1 B Sf Sb ∧
      ∀ x, 1 ≤ x → x ≤ 19 → ¬ 3 ∣ x → x ∉ B.range := by
  obtain ⟨B, Sf, Sb, hB, hF, hBw⟩ := zone_three R hR (by omega) h3
  rw [C3_eq_six hR83] at hF hBw
  refine ⟨B, Sf, Sb, hB, fun x hx1 hx hx3 => ?_⟩
  rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with h1 | h2
  · have e : x = fwdLift 3 1 ((x - 1) / 3) := by unfold fwdLift; omega
    rw [e]
    exact hF _ (by omega)
  · have e : x = bwdLift 3 1 ((x + 1) / 3) := by unfold bwdLift; omega
    rw [e]
    exact hBw _ (by omega) (by omega)

/-! ### Lemma Z5 -/

/-- The value of `W = (5⁻¹).val` in `ZMod R`, and `j = (5 W - 1) / R`, by the class of `R`
modulo `5`. -/
theorem zone_five_W (R : ℕ) (hR17 : 17 ≤ R) (h5 : ¬ 5 ∣ R) :
    let W := (((1 : ℕ) : ZMod R) * ((5 : ℕ) : ZMod R)⁻¹).val
    (R % 5 = 1 → 5 * W = 4 * R + 1) ∧ (R % 5 = 2 → 5 * W = 2 * R + 1) ∧
      (R % 5 = 3 → 5 * W = 3 * R + 1) ∧ (R % 5 = 4 → 5 * W = 1 * R + 1) := by
  intro W
  have : NeZero R := ⟨by omega⟩
  have hcop : Nat.Coprime 5 R := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5
  have key : ∀ j, j < 5 → 5 ∣ j * R + 1 → 5 * W = j * R + 1 := fun j hj hd => by
    have := val_inv_of_mul_eq (W := (j * R + 1) / 5) (j := j) hcop
      (by have := Nat.mul_le_mul_right R (show j ≤ 4 by omega); omega) (by omega)
    change W = _ at this
    omega
  exact ⟨fun h => key 4 (by omega) (by omega), fun h => key 2 (by omega) (by omega),
    fun h => key 3 (by omega) (by omega), fun h => key 1 (by omega) (by omega)⟩

/-- `j = (5 W - 1) / R` equals `4, 2, 3, 1` for `R ≡ 1, 2, 3, 4 (mod 5)`; in particular
`j ∈ {2, 4}` iff `R ≡ 1, 2 (mod 5)`. -/
theorem zone_five_j (R : ℕ) (hR17 : 17 ≤ R) (h5 : ¬ 5 ∣ R) :
    let W := (((1 : ℕ) : ZMod R) * ((5 : ℕ) : ZMod R)⁻¹).val
    (R % 5 = 1 → (5 * W - 1) / R = 4) ∧ (R % 5 = 2 → (5 * W - 1) / R = 2) ∧
      (R % 5 = 3 → (5 * W - 1) / R = 3) ∧ (R % 5 = 4 → (5 * W - 1) / R = 1) := by
  intro W
  obtain ⟨h1, h2, h3, h4⟩ := zone_five_W R hR17 h5
  have hR0 : 0 < R := by omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h1 h, Nat.add_sub_cancel, Nat.mul_div_cancel _ hR0]
  · rw [h2 h, Nat.add_sub_cancel, Nat.mul_div_cancel _ hR0]
  · rw [h3 h, Nat.add_sub_cancel, Nat.mul_div_cancel _ hR0]
  · rw [h4 h, Nat.add_sub_cancel, Nat.mul_div_cancel _ hR0]

/-- **Lemma Z5 (`W(5; R)`).** For odd `R ≥ 17` with `5 ∤ R` the M-block of Theorem `M_P` for
`m = 5`, `v = 1` on `ZMod R` leaves `x = 1` unused when `j ∈ {2, 4}` (`R ≡ 1, 2 (mod 5)`), and
`x = 4` unused when `j ∈ {1, 3}` (`R ≡ 3, 4 (mod 5)`). It uses no lift of the row `2` of `T_5`;
in particular `2` and `8` are unused. -/
theorem zone_five (R : ℕ) (hR : Odd R) (hR17 : 17 ≤ R) (h5 : ¬ 5 ∣ R) :
    ∃ (B : Block (R * 5)) (Sf Sb : Finset ℕ), IsMBlock 5 R 1 B Sf Sb ∧
      (R % 5 = 1 ∨ R % 5 = 2 → 1 ∉ B.range) ∧ (R % 5 = 3 ∨ R % 5 = 4 → 4 ∉ B.range) ∧
      (∀ x ∈ lifts 5 R 2, x ∉ B.range) ∧ 2 ∉ B.range ∧ 8 ∉ B.range := by
  obtain ⟨h, rfl⟩ := hR
  have hcop : Nat.Coprime 5 (2 * h + 1) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5
  have hm : Odd 5 := ⟨2, rfl⟩
  have main : ∃ (B : Block ((2 * h + 1) * 5)) (Sf Sb : Finset ℕ),
      IsMBlock 5 (2 * h + 1) 1 B Sf Sb ∧
      ((2 * h + 1) % 5 = 1 ∨ (2 * h + 1) % 5 = 2 → 1 ∉ B.range) ∧
      ((2 * h + 1) % 5 = 3 ∨ (2 * h + 1) % 5 = 4 → 4 ∉ B.range) := by
    have hW := fun (W j : ℕ) (hj : 5 * W = j * (2 * h + 1) + 1) (hW : W < 2 * h + 1) =>
      val_inv_of_mul_eq (m := 5) (j := j) hcop hW hj
    rcases (show h % 5 = 3 ∨ h % 5 = 0 ∨ h % 5 = 4 ∨ h % 5 = 1 by omega)
      with hc | hc | hc | hc
    · -- `R ≡ 2 (mod 5)`, `j = 2`: template `T1`, orientation `T1B`; `w ∉ E`
      have hO := T1B_orient (h := h) (W := (4 * h + 3) / 5) (by omega) (by omega) (by omega)
      obtain ⟨B, hB, -, -⟩ := exists_mBlockP_of_orient (v := 1) hcop hm le_rfl (by decide)
        (Nat.coprime_one_left 5) (hW _ 2 (by omega) (by omega)) (T1_valid (by omega)) hO
      refine ⟨B, _, _, hB, fun _ => ?_, fun h' => absurd h' (by omega)⟩
      change fwdLift 5 1 0 ∉ B.range
      refine fwdLift_not_mem_of_orient hB hm le_rfl (by decide) fun t ht hd ho => ?_
      have := cF_spec (hO.fwd t ht hd ho)
      have := T1M_spec (h := h) (t := t) (by omega)
      unfold T1des at hd
      omega
    · -- `R ≡ 1 (mod 5)`, `j = 4`: templates `T5` / `T2` with forward orientation; `w ∉ E`
      rcases Nat.even_or_odd h with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hO := T5F_orient (h := h) (W := (8 * h + 5) / 5) (by omega) (by omega) (by omega)
          (by omega)
        obtain ⟨B, hB, -, -⟩ := exists_mBlockP_of_orient (v := 1) hcop hm le_rfl (by decide)
          (Nat.coprime_one_left 5) (hW _ 4 (by omega) (by omega)) (T5_valid (by omega)
            (by omega)) hO
        refine ⟨B, _, _, hB, fun _ => ?_, fun h' => absurd h' (by omega)⟩
        change fwdLift 5 1 0 ∉ B.range
        refine fwdLift_not_mem_of_orient hB hm le_rfl (by decide) fun t ht hd ho => ?_
        have := cF_spec (hO.fwd t ht hd ho)
        have := T5M_spec (h := h) (t := t) (by omega)
        unfold T5des at hd
        omega
      · have hO := T2F_orient (h := h) (W := (8 * h + 5) / 5) (by omega) (by omega) (by omega)
          (by omega)
        obtain ⟨B, hB, -, -⟩ := exists_mBlockP_of_orient (v := 1) hcop hm le_rfl (by decide)
          (Nat.coprime_one_left 5) (hW _ 4 (by omega) (by omega)) (T2_valid (by omega)
            (by omega)) hO
        refine ⟨B, _, _, hB, fun _ => ?_, fun h' => absurd h' (by omega)⟩
        change fwdLift 5 1 0 ∉ B.range
        refine fwdLift_not_mem_of_orient hB hm le_rfl (by decide) fun t ht hd ho => ?_
        have := cF_spec (hO.fwd t ht hd ho)
        have := T2M_spec h t
        unfold T2des at hd
        omega
    · -- `R ≡ 4 (mod 5)`, `j = 1`: templates `T5` / `T2` with backward orientation; `1 - w ∉ E`
      rcases Nat.even_or_odd h with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hO := T5B_orient (h := h) (W := (2 * h + 2) / 5) (by omega) (by omega) (by omega)
          (by omega)
        obtain ⟨B, hB, -, -⟩ := exists_mBlockP_of_orient (v := 1) hcop hm le_rfl (by decide)
          (Nat.coprime_one_left 5) (hW _ 1 (by omega) (by omega)) (T5_valid (by omega)
            (by omega)) hO
        refine ⟨B, _, _, hB, fun h' => absurd h' (by omega), fun _ => ?_⟩
        change bwdLift 5 1 1 ∉ B.range
        refine bwdLift_not_mem_of_orient hB hm le_rfl (by decide) le_rfl fun t ht hd ho => ?_
        have := cB_spec (hO.bwd t ht hd ho)
        have := T5M_spec (h := h) (t := t) (by omega)
        unfold T5des at hd
        omega
      · have hO := T2B_orient (h := h) (W := (2 * h + 2) / 5) (by omega) (by omega) (by omega)
          (by omega)
        obtain ⟨B, hB, -, -⟩ := exists_mBlockP_of_orient (v := 1) hcop hm le_rfl (by decide)
          (Nat.coprime_one_left 5) (hW _ 1 (by omega) (by omega)) (T2_valid (by omega)
            (by omega)) hO
        refine ⟨B, _, _, hB, fun h' => absurd h' (by omega), fun _ => ?_⟩
        change bwdLift 5 1 1 ∉ B.range
        refine bwdLift_not_mem_of_orient hB hm le_rfl (by decide) le_rfl fun t ht hd ho => ?_
        have := cB_spec (hO.bwd t ht hd ho)
        have := T2M_spec h t
        unfold T2des at hd
        omega
    · -- `R ≡ 3 (mod 5)`, `j = 3`, `R ≥ 23`: template `T1`, orientation `T1F`; `1 - w ∉ E`
      have hO := T1F_orient (h := h) (W := (6 * h + 4) / 5) (by omega) (by omega) (by omega)
      obtain ⟨B, hB, -, -⟩ := exists_mBlockP_of_orient (v := 1) hcop hm le_rfl (by decide)
        (Nat.coprime_one_left 5) (hW _ 3 (by omega) (by omega)) (T1_valid (by omega)) hO
      refine ⟨B, _, _, hB, fun h' => absurd h' (by omega), fun _ => ?_⟩
      change bwdLift 5 1 1 ∉ B.range
      refine bwdLift_not_mem_of_orient hB hm le_rfl (by decide) le_rfl fun t ht hd ho => ?_
      have := cB_spec (hO.bwd t ht hd ho)
      have := T1M_spec (h := h) (t := t) (by omega)
      unfold T1des at hd
      omega
  obtain ⟨B, Sf, Sb, hB, h1, h4⟩ := main
  have hrow : ∀ x ∈ lifts 5 (2 * h + 1) 2, x ∉ B.range := fun x hx =>
    hB.not_mem_of_mem_lifts hm le_rfl (by decide) (by omega) (by decide) (by omega) hx
  refine ⟨B, Sf, Sb, hB, h1, h4, hrow, hrow _ ?_, hrow _ ?_⟩
  · exact mem_lifts.mpr (Or.inl ⟨0, Nat.zero_le _, rfl⟩)
  · exact mem_lifts.mpr (Or.inr ⟨2, by omega, by omega, rfl⟩)

/-! ### Lemma Z7 -/

/-- **Lemma Z7 (`W(7; R)`).** For odd `R ≥ 11` with `7 ∤ R` the M-block of Theorem `M_P` for
`m = 7`, `v = 1` on `ZMod R` uses no lift of the rows `2` and `3` of `T_7`; in particular `2`,
`4` and `5` are unused. -/
theorem zone_seven (R : ℕ) (hR : Odd R) (hR11 : 11 ≤ R) (h7 : ¬ 7 ∣ R) :
    ∃ (B : Block (R * 7)) (Sf Sb : Finset ℕ), IsMBlock 7 R 1 B Sf Sb ∧
      (∀ x ∈ lifts 7 R 2, x ∉ B.range) ∧ (∀ x ∈ lifts 7 R 3, x ∉ B.range) ∧
      2 ∉ B.range ∧ 4 ∉ B.range ∧ 5 ∉ B.range := by
  have hm : Odd 7 := ⟨3, rfl⟩
  have hcop : Nat.Coprime R 7 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7).symm
  obtain ⟨B, Sf, Sb, hB⟩ := exists_mBlockP_of_odd_ge_11 7 R 1 hm hR hR11 hcop le_rfl
    (by decide) (Nat.coprime_one_left 7) (fun hd => by have := Nat.le_of_dvd one_pos hd; omega)
  have h2 : ∀ x ∈ lifts 7 R 2, x ∉ B.range := fun x hx =>
    hB.not_mem_of_mem_lifts hm le_rfl (by decide) (by omega) (by decide) (by omega) hx
  have h3 : ∀ x ∈ lifts 7 R 3, x ∉ B.range := fun x hx =>
    hB.not_mem_of_mem_lifts hm le_rfl (by decide) (by omega) (by decide) (by omega) hx
  refine ⟨B, Sf, Sb, hB, h2, h3, h2 _ ?_, h3 _ ?_, h2 _ ?_⟩
  · exact mem_lifts.mpr (Or.inl ⟨0, Nat.zero_le _, rfl⟩)
  · exact mem_lifts.mpr (Or.inr ⟨1, le_rfl, by omega, rfl⟩)
  · exact mem_lifts.mpr (Or.inr ⟨1, le_rfl, by omega, rfl⟩)

end AutoMath.OpenDiscovery.AllOdd
