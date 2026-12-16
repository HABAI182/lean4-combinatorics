import AutoMath.OpenDiscovery.SquareFree.Lifts

/-!
# Zigzag walks and the six M-block templates

Let `p = 2h + 1`. A *zigzag* on an arc `[s, s + L - 1]` visits the arc alternately from the two
ends. There are four modes:

* `iL` visits `s, s + L - 1, s + 1, s + L - 2, …` (inwards, starting on the left);
* `iR` is its mirror image `s + L - 1, s, s + L - 2, s + 1, …`;
* `oR` and `oL` are the reversals of `iL` and `iR` (outwards).

Each mode visits every point of the arc exactly once (`image_iL`, …), and the step from the
`i`-th to the `(i + 1)`-st vertex is `(-1) ^ i * (L - 1 - i)` for `iL` (`iL_step`), and the
corresponding mirrored / reversed formula for the other modes.

A *template* concatenates zigzags on arcs partitioning `[0, 2h]` (in "`v`-coordinates") and
rescales by `β⁻¹` with `β ∈ {1, 2, 1/2}` (`half`, `dbl`). We record a template as a time-indexed
closed walk `Y : ℕ → ℕ` on `[0, 2h]` (time `t ∈ [0, 2h]`), together with its signed moves
`M t ∈ [-h, h]` (`Y (t + 1) ≡ Y t + M t (mod p)`) and the set `des` of *designated* times, whose
moves are `1, 2, …, h`, each exactly once. All of this is packaged in `WalkValid`.

The six templates are `T1` (`β = 1`, all `h ≥ 2`), `T2`, `T4` (`β = 2`, `h` odd), `T5`, `T6`
(`β = 2`, `h` even) and `TC` (`β = 1/2`). Their moves are given in closed form (`T1M_spec`, …).
The non-designated moves (the *extras*, `h + 1` of them) are

* `T1`: `-[1, h-1] ∪ {1, h}`;
* `T2`: `[1, h] ∪ {(h+1)/2}`;
* `T4`: `-([1, h] ∖ {(h+1)/2}) ∪ {(h+1)/2, h}`;
* `T5`: `([1, h] ∖ {h-1}) ∪ {h/2, -1}`;
* `T6`: `([1, h] ∖ {2, h-2}) ∪ {h/2+1, h-1, -h}`;
* `TC`: `-([1, h] ∖ {3}) ∪ {-1, -2}`.

## Main results

* `zz_lt`, `zz_inj`, `image_zz`, `zz_step` and the corresponding statements for `iL`, `iR`,
  `oL`, `oR` — the zigzag machinery.
* `WalkValid.bijective` — the vertex sequence of a valid walk is a bijection
  `Fin (2h + 1) → ZMod (2h + 1)`.
* `T1_valid`, `T2_valid`, `T4_valid`, `T5_valid`, `T6_valid`, `TC_valid`.
* `card_filter_range_of_step` — counting a filter of `range N` by a closed form.
-/

namespace AutoMath.OpenDiscovery.SquareFree

open Finset

/-- Close a goal `A₁ ∨ A₂ ∨ … ∨ Aₙ` of linear arithmetic facts disjunct by disjunct. -/
macro "omega_disj" : tactic => `(tactic| ((repeat (first | (left; omega) | right)) <;> omega))

/-! ### Zigzag arcs -/

/-- Offset of the `i`-th vertex of the inward-left zigzag on an arc of length `L`:
`0, L - 1, 1, L - 2, 2, …`. -/
def zz (L i : ℕ) : ℕ := if i % 2 = 0 then i / 2 else L - 1 - i / 2

/-- Inward-left zigzag on `[s, s + L - 1]`: `s, s + L - 1, s + 1, …`. -/
def iL (s L i : ℕ) : ℕ := s + zz L i

/-- Inward-right zigzag on `[s, s + L - 1]`: `s + L - 1, s, s + L - 2, …`. -/
def iR (s L i : ℕ) : ℕ := s + (L - 1 - zz L i)

/-- Outward-right zigzag on `[s, s + L - 1]`: the reversal of `iL`. -/
def oR (s L i : ℕ) : ℕ := s + zz L (L - 1 - i)

/-- Outward-left zigzag on `[s, s + L - 1]`: the reversal of `iR`. -/
def oL (s L i : ℕ) : ℕ := s + (L - 1 - zz L (L - 1 - i))

theorem zz_lt {L i : ℕ} (hi : i < L) : zz L i < L := by
  unfold zz; split_ifs <;> omega

theorem zz_inj {L i j : ℕ} (hi : i < L) (hj : j < L) (h : zz L i = zz L j) : i = j := by
  unfold zz at h; split_ifs at h <;> omega

theorem zz_zero (L : ℕ) : zz L 0 = 0 := rfl

theorem zz_one (L : ℕ) : zz L 1 = L - 1 := by
  simp [zz]

theorem zz_last {L : ℕ} (hL : 1 ≤ L) : zz L (L - 1) = L / 2 := by
  unfold zz; split_ifs <;> omega

theorem neg_one_pow_eq_ite (i : ℕ) : (-1 : ℤ) ^ i = if i % 2 = 0 then 1 else -1 := by
  split_ifs with hi
  · exact (Nat.even_iff.mpr hi).neg_one_pow
  · exact (Nat.odd_iff.mpr (by omega)).neg_one_pow

/-- **Zigzag step.** The step from the `i`-th to the `(i + 1)`-st vertex of `iL` is
`(-1) ^ i * (L - 1 - i)`, i.e. `L - 1, -(L - 2), L - 3, …`. -/
theorem zz_step {L i : ℕ} (hi : i + 1 < L) :
    (zz L (i + 1) : ℤ) - zz L i = (-1) ^ i * ((L : ℤ) - 1 - i) := by
  rw [neg_one_pow_eq_ite]
  unfold zz; split_ifs <;> omega

/-- The image of a map `range L → [s, s + L)` that is injective on `range L` is all of
`[s, s + L)`. -/
theorem image_eq_Ico_of_injOn {f : ℕ → ℕ} {s L : ℕ} (hlt : ∀ i < L, s ≤ f i ∧ f i < s + L)
    (hinj : ∀ i < L, ∀ j < L, f i = f j → i = j) : (range L).image f = Ico s (s + L) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_Ico]
    exact hlt i hi
  · rw [card_image_of_injOn, card_range, Nat.card_Ico]
    · omega
    · intro i hi j hj h
      exact hinj i (mem_range.mp hi) j (mem_range.mp hj) h

theorem image_zz (L : ℕ) : (range L).image (zz L) = range L := by
  have := image_eq_Ico_of_injOn (f := zz L) (s := 0) (L := L)
    (fun i hi => ⟨Nat.zero_le _, by have := zz_lt hi; omega⟩) (fun i hi j hj h => zz_inj hi hj h)
  rwa [zero_add, ← range_eq_Ico] at this

theorem iL_mem {s L i : ℕ} (hi : i < L) : s ≤ iL s L i ∧ iL s L i < s + L := by
  have := zz_lt hi; unfold iL; omega

theorem iR_mem {s L i : ℕ} (hi : i < L) : s ≤ iR s L i ∧ iR s L i < s + L := by
  have := zz_lt hi; unfold iR; omega

theorem oR_mem {s L i : ℕ} (hi : i < L) : s ≤ oR s L i ∧ oR s L i < s + L := by
  have := zz_lt (L := L) (i := L - 1 - i) (by omega); unfold oR; omega

theorem oL_mem {s L i : ℕ} (hi : i < L) : s ≤ oL s L i ∧ oL s L i < s + L := by
  have := zz_lt (L := L) (i := L - 1 - i) (by omega); unfold oL; omega

theorem iL_inj {s L i j : ℕ} (hi : i < L) (hj : j < L) (h : iL s L i = iL s L j) : i = j :=
  zz_inj hi hj (by unfold iL at h; omega)

theorem iR_inj {s L i j : ℕ} (hi : i < L) (hj : j < L) (h : iR s L i = iR s L j) : i = j := by
  have := zz_lt hi; have := zz_lt hj
  exact zz_inj hi hj (by unfold iR at h; omega)

theorem oR_inj {s L i j : ℕ} (hi : i < L) (hj : j < L) (h : oR s L i = oR s L j) : i = j := by
  have := zz_inj (L := L) (i := L - 1 - i) (j := L - 1 - j) (by omega) (by omega)
    (by unfold oR at h; omega)
  omega

theorem oL_inj {s L i j : ℕ} (hi : i < L) (hj : j < L) (h : oL s L i = oL s L j) : i = j := by
  have := zz_lt (L := L) (i := L - 1 - i) (by omega)
  have := zz_lt (L := L) (i := L - 1 - j) (by omega)
  have := zz_inj (L := L) (i := L - 1 - i) (j := L - 1 - j) (by omega) (by omega)
    (by unfold oL at h; omega)
  omega

/-- Each zigzag mode visits every point of its arc exactly once. -/
theorem image_iL (s L : ℕ) : (range L).image (iL s L) = Ico s (s + L) :=
  image_eq_Ico_of_injOn (fun _ hi => iL_mem hi) (fun _ hi _ hj h => iL_inj hi hj h)

theorem image_iR (s L : ℕ) : (range L).image (iR s L) = Ico s (s + L) :=
  image_eq_Ico_of_injOn (fun _ hi => iR_mem hi) (fun _ hi _ hj h => iR_inj hi hj h)

theorem image_oR (s L : ℕ) : (range L).image (oR s L) = Ico s (s + L) :=
  image_eq_Ico_of_injOn (fun _ hi => oR_mem hi) (fun _ hi _ hj h => oR_inj hi hj h)

theorem image_oL (s L : ℕ) : (range L).image (oL s L) = Ico s (s + L) :=
  image_eq_Ico_of_injOn (fun _ hi => oL_mem hi) (fun _ hi _ hj h => oL_inj hi hj h)

/-! Endpoints. -/

theorem iL_first (s L : ℕ) : iL s L 0 = s := rfl

theorem iL_last {s L : ℕ} (hL : 1 ≤ L) : iL s L (L - 1) = s + L / 2 := by
  rw [iL, zz_last hL]

theorem iR_first (s L : ℕ) : iR s L 0 = s + (L - 1) := by
  rw [iR, zz_zero, Nat.sub_zero]

theorem iR_last {s L : ℕ} (hL : 1 ≤ L) : iR s L (L - 1) = s + (L - 1) / 2 := by
  rw [iR, zz_last hL]; omega

theorem oR_first {s L : ℕ} (hL : 1 ≤ L) : oR s L 0 = s + L / 2 := by
  rw [oR, Nat.sub_zero, zz_last hL]

theorem oR_last (s L : ℕ) : oR s L (L - 1) = s := by
  rw [oR, Nat.sub_self, zz_zero, add_zero]

theorem oL_first {s L : ℕ} (hL : 1 ≤ L) : oL s L 0 = s + (L - 1) / 2 := by
  rw [oL, Nat.sub_zero, zz_last hL]; omega

theorem oL_last (s L : ℕ) : oL s L (L - 1) = s + (L - 1) := by
  rw [oL, Nat.sub_self, zz_zero, Nat.sub_zero]

/-! Steps. The step of `iR` is the negative of that of `iL`; the steps of `oR` and `oL` are those
of `iL` and `iR` read backwards. -/

theorem iL_step {s L i : ℕ} (hi : i + 1 < L) :
    (iL s L (i + 1) : ℤ) - iL s L i = (-1) ^ i * ((L : ℤ) - 1 - i) := by
  rw [← zz_step hi]; unfold iL; push_cast; omega

theorem iR_step {s L i : ℕ} (hi : i + 1 < L) :
    (iR s L (i + 1) : ℤ) - iR s L i = (-1) ^ (i + 1) * ((L : ℤ) - 1 - i) := by
  rw [neg_one_pow_eq_ite]
  unfold iR zz; split_ifs <;> omega

theorem oR_step {s L i : ℕ} (hi : i + 1 < L) :
    (oR s L (i + 1) : ℤ) - oR s L i = (-1) ^ (L - 1 - i) * ((i : ℤ) + 1) := by
  rw [neg_one_pow_eq_ite]
  unfold oR zz; split_ifs <;> omega

theorem oL_step {s L i : ℕ} (hi : i + 1 < L) :
    (oL s L (i + 1) : ℤ) - oL s L i = (-1) ^ (L - i) * ((i : ℤ) + 1) := by
  rw [neg_one_pow_eq_ite]
  unfold oL zz; split_ifs <;> omega

/-! ### Rescaling by `β⁻¹` -/

/-- Multiplication by `2⁻¹` on `[0, p)` (for odd `p`). -/
def half (p v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (v + p) / 2

/-- Multiplication by `2` on `[0, p)`. -/
def dbl (p v : ℕ) : ℕ := if 2 * v < p then 2 * v else 2 * v - p

theorem half_spec {p : ℕ} (hp : p % 2 = 1) (v : ℕ) :
    2 * half p v = v ∨ 2 * half p v = v + p := by
  unfold half; split_ifs <;> omega

theorem dbl_spec (p v : ℕ) : (2 * v < p ∧ dbl p v = 2 * v) ∨ (p ≤ 2 * v ∧ dbl p v + p = 2 * v) := by
  unfold dbl; split_ifs <;> omega

theorem dbl_lt {p v : ℕ} (hv : v < p) : dbl p v < p := by
  unfold dbl; split_ifs <;> omega

/-! ### Valid walks -/

/-- `b ≡ a + μ (mod 2h + 1)`, with an explicit quotient in `{-1, 0, 1}`. -/
def StepRel (h a b : ℕ) (μ : ℤ) : Prop :=
  (b : ℤ) = a + μ ∨ (b : ℤ) = a + μ + (2 * h + 1) ∨ (b : ℤ) = a + μ - (2 * h + 1)

/-- A closed walk `Y 0, Y 1, …, Y (2h), Y 0` through all of `[0, 2h]` with signed moves
`M t ∈ [-h, h] ∖ {0}`, whose designated moves `M t` (`t ∈ des`) are `1, …, h`, each once. -/
structure WalkValid (h : ℕ) (Y : ℕ → ℕ) (M : ℕ → ℤ) (des : ℕ → Prop) : Prop where
  Y_le : ∀ t ≤ 2 * h, Y t ≤ 2 * h
  Y_inj : ∀ t ≤ 2 * h, ∀ t' ≤ 2 * h, Y t = Y t' → t = t'
  step : ∀ t < 2 * h, StepRel h (Y t) (Y (t + 1)) (M t)
  wrap : StepRel h (Y (2 * h)) (Y 0) (M (2 * h))
  M_le : ∀ t ≤ 2 * h, -(h : ℤ) ≤ M t ∧ M t ≤ h ∧ M t ≠ 0
  des_pos : ∀ t ≤ 2 * h, des t → 0 < M t
  des_inj : ∀ t ≤ 2 * h, ∀ t' ≤ 2 * h, des t → des t' → M t = M t' → t = t'
  des_cov : ∀ j : ℕ, 1 ≤ j → j ≤ h → ∃ t ≤ 2 * h, des t ∧ M t = j

/-- The vertex sequence of a valid walk is a bijection `Fin (2h + 1) → ZMod (2h + 1)`. -/
theorem WalkValid.bijective {h : ℕ} {Y : ℕ → ℕ} {M : ℕ → ℤ} {des : ℕ → Prop}
    (hW : WalkValid h Y M des) :
    Function.Bijective (fun t : Fin (2 * h + 1) => (Y t : ZMod (2 * h + 1))) := by
  rw [Fintype.bijective_iff_injective_and_card, ZMod.card, Fintype.card_fin]
  refine ⟨fun t t' htt => ?_, rfl⟩
  have h1 := hW.Y_le t (by omega)
  have h2 := hW.Y_le t' (by omega)
  have := congrArg ZMod.val htt
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (show Y t < 2 * h + 1 by omega),
    Nat.mod_eq_of_lt (show Y t' < 2 * h + 1 by omega)] at this
  exact Fin.ext (hW.Y_inj t (by omega) t' (by omega) this)

/-! ### Counting by a closed form -/

/-- Count a filter of `range N` by a closed form `g` that increases exactly at the members. -/
theorem card_filter_range_of_step {P : ℕ → Prop} [DecidablePred P] (g : ℕ → ℕ) (N : ℕ)
    (h0 : g 0 = 0) (hs : ∀ n < N, (P n → g (n + 1) = g n + 1) ∧ (¬ P n → g (n + 1) = g n)) :
    ((range N).filter P).card = g N := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    have ih' := ih fun n hn => hs n (by omega)
    have hN := hs N (Nat.lt_succ_self N)
    rw [range_add_one, filter_insert]
    split_ifs with hP
    · rw [card_insert_of_notMem (by simp), ih', hN.1 hP]
    · rw [ih', hN.2 hP]

/-- `#{t ∈ [lo, min n hi) : t even}`. -/
def cntE (lo hi n : ℕ) : ℕ := (min n hi + 1) / 2 - (min (min n hi) lo + 1) / 2

/-- `#{t ∈ [lo, min n hi) : t odd}`. -/
def cntO (lo hi n : ℕ) : ℕ := min n hi / 2 - min (min n hi) lo / 2

/-- `1` if `a < n`, else `0`. -/
def ind (a n : ℕ) : ℕ := min n (a + 1) - min n a

/-! ### Template `T1` (`β = 1`, arcs `h + 1, h`, modes `iL, oL`) -/

/-- `T1` in `v`-coordinates (`= y`-coordinates). -/
def T1v (h t : ℕ) : ℕ := if t ≤ h then iL 0 (h + 1) t else oL (h + 1) h (t - (h + 1))

/-- The moves of `T1`. -/
def T1M (h t : ℕ) : ℤ :=
  if t = h then h else if t = 2 * h then 1 else if t % 2 = 0 then (h : ℤ) - t else (t : ℤ) - h

/-- Designated times of `T1`. -/
def T1des (h t : ℕ) : Prop := (t < h ∧ t % 2 = 0) ∨ (h < t ∧ t < 2 * h ∧ t % 2 = 1)

instance (h : ℕ) : DecidablePred (T1des h) := fun _ => by unfold T1des; infer_instance

theorem T1v_spec {h t : ℕ} (ht : t ≤ 2 * h) :
    (t ≤ h ∧ t % 2 = 0 ∧ T1v h t = t / 2) ∨ (t ≤ h ∧ t % 2 = 1 ∧ T1v h t = h - t / 2) ∨
      (h < t ∧ t % 2 = 0 ∧ T1v h t = h + t / 2) ∨
      (h < t ∧ t % 2 = 1 ∧ T1v h t = 2 * h + 1 - (t + 1) / 2) := by
  unfold T1v iL oL zz; split_ifs <;> omega_disj

theorem T1M_spec {h t : ℕ} (hh : 1 ≤ h) :
    (t = h ∧ T1M h t = h) ∨ (t = 2 * h ∧ T1M h t = 1) ∨
      (t ≠ h ∧ t ≠ 2 * h ∧ t % 2 = 0 ∧ T1M h t = (h : ℤ) - t) ∨
      (t ≠ h ∧ t ≠ 2 * h ∧ t % 2 = 1 ∧ T1M h t = (t : ℤ) - h) := by
  unfold T1M; split_ifs <;> omega_disj

theorem T1_valid {h : ℕ} (hh : 2 ≤ h) : WalkValid h (T1v h) (T1M h) (T1des h) where
  Y_le t ht := by have := T1v_spec ht; omega
  Y_inj t ht t' ht' e := by have := T1v_spec ht; have := T1v_spec ht'; omega
  step t ht := by
    have := T1v_spec ht.le; have := T1v_spec (show t + 1 ≤ 2 * h by omega)
    have := T1M_spec (h := h) (t := t) (by omega); unfold StepRel; omega
  wrap := by
    have := T1v_spec (le_refl (2 * h)); have := T1v_spec (h := h) (t := 0) (by omega)
    have := T1M_spec (h := h) (t := 2 * h) (by omega); unfold StepRel; omega
  M_le t ht := by have := T1M_spec (h := h) (t := t) (by omega); omega
  des_pos t ht hd := by have := T1M_spec (h := h) (t := t) (by omega); unfold T1des at hd; omega
  des_inj t ht t' ht' hd hd' e := by
    have := T1M_spec (h := h) (t := t) (by omega); have := T1M_spec (h := h) (t := t') (by omega)
    unfold T1des at hd hd'; omega
  des_cov j hj1 hj := by
    by_cases hp : (h - j) % 2 = 0
    · refine ⟨h - j, by omega, by unfold T1des; omega, ?_⟩
      have := T1M_spec (h := h) (t := h - j) (by omega); omega
    · refine ⟨h + j, by omega, by unfold T1des; omega, ?_⟩
      have := T1M_spec (h := h) (t := h + j) (by omega); omega

/-! ### Template `T2` (`h` odd; `β = 2`, arcs `1, 2h`, modes `iL, oR`) -/

/-- `T2` in `v`-coordinates. -/
def T2v (h t : ℕ) : ℕ := if t < 1 then iL 0 1 t else oR 1 (2 * h) (t - 1)

/-- `T2` in `y`-coordinates. -/
def T2Y (h t : ℕ) : ℕ := half (2 * h + 1) (T2v h t)

/-- The moves of `T2`. -/
def T2M (h t : ℕ) : ℤ :=
  if t = 0 then (((h + 1) / 2 : ℕ) : ℤ) else if t = 2 * h then h
  else if t % 2 = 1 then (h : ℤ) - (((t - 1) / 2 : ℕ) : ℤ) else ((t / 2 : ℕ) : ℤ)

/-- Designated times of `T2`. -/
def T2des (_h t : ℕ) : Prop := t % 2 = 1

instance (h : ℕ) : DecidablePred (T2des h) := fun _ => by unfold T2des; infer_instance

theorem T2v_spec {h t : ℕ} (ht : t ≤ 2 * h) :
    (t = 0 ∧ T2v h t = 0) ∨ (0 < t ∧ t % 2 = 0 ∧ T2v h t = 1 + h - t / 2) ∨
      (t % 2 = 1 ∧ T2v h t = h + (t + 1) / 2) := by
  unfold T2v iL oR zz; split_ifs <;> omega_disj

theorem T2M_spec (h t : ℕ) :
    (t = 0 ∧ T2M h t = (((h + 1) / 2 : ℕ) : ℤ)) ∨ (t ≠ 0 ∧ t = 2 * h ∧ T2M h t = h) ∨
      (t ≠ 0 ∧ t ≠ 2 * h ∧ t % 2 = 1 ∧ T2M h t = (h : ℤ) - (((t - 1) / 2 : ℕ) : ℤ)) ∨
      (t ≠ 0 ∧ t ≠ 2 * h ∧ t % 2 = 0 ∧ T2M h t = ((t / 2 : ℕ) : ℤ)) := by
  unfold T2M; split_ifs <;> omega_disj

theorem T2_valid {h : ℕ} (hh : 3 ≤ h) (hodd : h % 2 = 1) :
    WalkValid h (T2Y h) (T2M h) (T2des h) where
  Y_le t ht := by
    have := T2v_spec ht; have := half_spec (p := 2 * h + 1) (by omega) (T2v h t)
    unfold T2Y; omega
  Y_inj t ht t' ht' e := by
    have := T2v_spec ht; have := T2v_spec ht'
    have := half_spec (p := 2 * h + 1) (by omega) (T2v h t)
    have := half_spec (p := 2 * h + 1) (by omega) (T2v h t')
    unfold T2Y at e; omega
  step t ht := by
    have := T2v_spec ht.le; have := T2v_spec (show t + 1 ≤ 2 * h by omega)
    have := half_spec (p := 2 * h + 1) (by omega) (T2v h t)
    have := half_spec (p := 2 * h + 1) (by omega) (T2v h (t + 1))
    have := T2M_spec h t; unfold StepRel T2Y; omega
  wrap := by
    have := T2v_spec (le_refl (2 * h)); have := T2v_spec (h := h) (t := 0) (by omega)
    have := half_spec (p := 2 * h + 1) (by omega) (T2v h (2 * h))
    have := half_spec (p := 2 * h + 1) (by omega) (T2v h 0)
    have := T2M_spec h (2 * h); unfold StepRel T2Y; omega
  M_le t ht := by have := T2M_spec h t; omega
  des_pos t ht hd := by have := T2M_spec h t; unfold T2des at hd; omega
  des_inj t ht t' ht' hd hd' e := by
    have := T2M_spec h t; have := T2M_spec h t'; unfold T2des at hd hd'; omega
  des_cov j hj1 hj := by
    refine ⟨2 * (h - j) + 1, by omega, by unfold T2des; omega, ?_⟩
    have := T2M_spec h (2 * (h - j) + 1); omega

/-! ### Template `T4` (`h` odd; `β = 2`, arcs `h, h + 1`, modes `iR, oR`) -/

/-- `T4` in `v`-coordinates. -/
def T4v (h t : ℕ) : ℕ := if t < h then iR 0 h t else oR h (h + 1) (t - h)

/-- `T4` in `y`-coordinates. -/
def T4Y (h t : ℕ) : ℕ := half (2 * h + 1) (T4v h t)

/-- The moves of `T4`. -/
def T4M (h t : ℕ) : ℤ :=
  if t = h - 1 then (((h + 1) / 2 : ℕ) : ℤ) else if t = 2 * h then h
  else if t < h - 1 then
    (if t % 2 = 0 then -((((h - 1) / 2 - t / 2 : ℕ)) : ℤ)
      else -((((h + 3) / 2 + (t - 1) / 2 : ℕ)) : ℤ))
  else if (t - h) % 2 = 0 then (((h - (t - h) / 2 : ℕ)) : ℤ) else ((((t - h + 1) / 2 : ℕ)) : ℤ)

/-- Designated times of `T4`. -/
def T4des (h t : ℕ) : Prop := h ≤ t ∧ t < 2 * h

instance (h : ℕ) : DecidablePred (T4des h) := fun _ => by unfold T4des; infer_instance

theorem T4v_spec {h t : ℕ} (ht : t ≤ 2 * h) :
    (t < h ∧ t % 2 = 0 ∧ T4v h t = h - 1 - t / 2) ∨ (t < h ∧ t % 2 = 1 ∧ T4v h t = t / 2) ∨
      (h ≤ t ∧ t % 2 = 0 ∧ T4v h t = 2 * h - t / 2) ∨
      (h ≤ t ∧ t % 2 = 1 ∧ T4v h t = h + (t + 1) / 2) := by
  unfold T4v iR oR zz; split_ifs <;> omega_disj

theorem T4M_spec {h t : ℕ} (hh : 3 ≤ h) (ht : t ≤ 2 * h) :
    (t = h - 1 ∧ T4M h t = (((h + 1) / 2 : ℕ) : ℤ)) ∨ (t = 2 * h ∧ T4M h t = h) ∨
      (t < h - 1 ∧ t % 2 = 0 ∧ T4M h t = -((((h - 1) / 2 - t / 2 : ℕ)) : ℤ)) ∨
      (t < h - 1 ∧ t % 2 = 1 ∧ T4M h t = -((((h + 3) / 2 + (t - 1) / 2 : ℕ)) : ℤ)) ∨
      (h ≤ t ∧ t < 2 * h ∧ (t - h) % 2 = 0 ∧ T4M h t = (((h - (t - h) / 2 : ℕ)) : ℤ)) ∨
      (h ≤ t ∧ t < 2 * h ∧ (t - h) % 2 = 1 ∧ T4M h t = ((((t - h + 1) / 2 : ℕ)) : ℤ)) := by
  unfold T4M; split_ifs <;> omega_disj

theorem T4_step {h t : ℕ} (hh : 3 ≤ h) (hodd : h % 2 = 1) (ht : t < 2 * h) :
    StepRel h (T4Y h t) (T4Y h (t + 1)) (T4M h t) := by
  have h1 := T4v_spec ht.le
  have h2 := T4v_spec (show t + 1 ≤ 2 * h by omega)
  have h3 := half_spec (p := 2 * h + 1) (by omega) (T4v h t)
  have h4 := half_spec (p := 2 * h + 1) (by omega) (T4v h (t + 1))
  have h5 := T4M_spec (h := h) (t := t) hh ht.le
  unfold StepRel T4Y
  generalize T4v h t = a at *
  generalize T4v h (t + 1) = b at *
  generalize T4M h t = c at *
  generalize half (2 * h + 1) a = x at *
  generalize half (2 * h + 1) b = y at *
  rcases (show (t < h - 1 ∧ t % 2 = 0) ∨ (t < h - 1 ∧ t % 2 = 1) ∨ t = h - 1 ∨
      (h ≤ t ∧ (t - h) % 2 = 0) ∨ (h ≤ t ∧ (t - h) % 2 = 1) by omega) with r | r | r | r | r
  · have ha : a = h - 1 - t / 2 := by rcases h1 with h1 | h1 | h1 | h1 <;> omega
    have hb : b = (t + 1) / 2 := by rcases h2 with h2 | h2 | h2 | h2 <;> omega
    have hc : c = -((((h - 1) / 2 - t / 2 : ℕ)) : ℤ) := by
      rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 <;> omega
    subst ha hb hc; omega
  · have ha : a = t / 2 := by rcases h1 with h1 | h1 | h1 | h1 <;> omega
    have hb : b = h - 1 - (t + 1) / 2 := by rcases h2 with h2 | h2 | h2 | h2 <;> omega
    have hc : c = -((((h + 3) / 2 + (t - 1) / 2 : ℕ)) : ℤ) := by
      rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 <;> omega
    subst ha hb hc; omega
  · have ha : a = h - 1 - t / 2 := by rcases h1 with h1 | h1 | h1 | h1 <;> omega
    have hb : b = h + (t + 2) / 2 := by rcases h2 with h2 | h2 | h2 | h2 <;> omega
    have hc : c = (((h + 1) / 2 : ℕ) : ℤ) := by
      rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 <;> omega
    subst ha hb hc; omega
  · have ha : a = h + (t + 1) / 2 := by rcases h1 with h1 | h1 | h1 | h1 <;> omega
    have hb : b = 2 * h - (t + 1) / 2 := by rcases h2 with h2 | h2 | h2 | h2 <;> omega
    have hc : c = (((h - (t - h) / 2 : ℕ)) : ℤ) := by
      rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 <;> omega
    subst ha hb hc; omega
  · have ha : a = 2 * h - t / 2 := by rcases h1 with h1 | h1 | h1 | h1 <;> omega
    have hb : b = h + (t + 2) / 2 := by rcases h2 with h2 | h2 | h2 | h2 <;> omega
    have hc : c = ((((t - h + 1) / 2 : ℕ)) : ℤ) := by
      rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 <;> omega
    subst ha hb hc; omega

theorem T4_desInj {h t t' : ℕ} (hh : 3 ≤ h) (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (hd : T4des h t) (hd' : T4des h t') (e : T4M h t = T4M h t') : t = t' := by
  unfold T4des at hd hd'
  have h1 := T4M_spec (h := h) (t := t) hh ht
  have h2 := T4M_spec (h := h) (t := t') hh ht'
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
    omega

theorem T4_valid {h : ℕ} (hh : 3 ≤ h) (hodd : h % 2 = 1) :
    WalkValid h (T4Y h) (T4M h) (T4des h) where
  Y_le t ht := by
    have := T4v_spec ht; have := half_spec (p := 2 * h + 1) (by omega) (T4v h t)
    unfold T4Y; omega
  Y_inj t ht t' ht' e := by
    have := T4v_spec ht; have := T4v_spec ht'
    have := half_spec (p := 2 * h + 1) (by omega) (T4v h t)
    have := half_spec (p := 2 * h + 1) (by omega) (T4v h t')
    unfold T4Y at e; omega
  step _ ht := T4_step hh hodd ht
  wrap := by
    have := T4v_spec (le_refl (2 * h)); have := T4v_spec (h := h) (t := 0) (by omega)
    have := half_spec (p := 2 * h + 1) (by omega) (T4v h (2 * h))
    have := half_spec (p := 2 * h + 1) (by omega) (T4v h 0)
    have := T4M_spec (h := h) (t := 2 * h) hh (by omega); unfold StepRel T4Y; omega
  M_le t ht := by have := T4M_spec (h := h) (t := t) hh (by omega); omega
  des_pos t ht hd := by
    have := T4M_spec (h := h) (t := t) hh (by omega); unfold T4des at hd; omega
  des_inj _ ht _ ht' hd hd' e := T4_desInj hh ht ht' hd hd' e
  des_cov j hj1 hj := by
    by_cases hc : (h + 1) / 2 ≤ j
    · refine ⟨h + 2 * (h - j), by omega, by unfold T4des; omega, ?_⟩
      have := T4M_spec (h := h) (t := h + 2 * (h - j)) hh (by omega); omega
    · refine ⟨h + 2 * j - 1, by omega, by unfold T4des; omega, ?_⟩
      have := T4M_spec (h := h) (t := h + 2 * j - 1) hh (by omega); omega

/-! ### Template `T5` (`h` even; `β = 2`, arcs `3, 2h - 2`, modes `iL, iR`) -/

/-- `T5` in `v`-coordinates. -/
def T5v (h t : ℕ) : ℕ := if t < 3 then iL 0 3 t else iR 3 (2 * h - 2) (t - 3)

/-- `T5` in `y`-coordinates. -/
def T5Y (h t : ℕ) : ℕ := half (2 * h + 1) (T5v h t)

/-- The moves of `T5`. -/
def T5M (h t : ℕ) : ℤ :=
  if t = 0 then 1 else if t = 1 then h else if t = 2 then -1
  else if t = 2 * h then ((h / 2 : ℕ) : ℤ)
  else if t % 2 = 1 then (((t + 1) / 2 : ℕ) : ℤ) else (((h - t / 2 : ℕ)) : ℤ)

/-- Designated times of `T5`. -/
def T5des (_h t : ℕ) : Prop := t = 0 ∨ (3 ≤ t ∧ t % 2 = 1)

instance (h : ℕ) : DecidablePred (T5des h) := fun _ => by unfold T5des; infer_instance

theorem T5v_spec {h t : ℕ} (hh : 2 ≤ h) (ht : t ≤ 2 * h) :
    (t < 3 ∧ t % 2 = 0 ∧ T5v h t = t / 2) ∨ (t = 1 ∧ T5v h t = 2) ∨
      (3 ≤ t ∧ t % 2 = 1 ∧ T5v h t = 2 * h - (t - 3) / 2) ∨
      (3 ≤ t ∧ t % 2 = 0 ∧ T5v h t = t / 2 + 1) := by
  unfold T5v iL iR zz; split_ifs <;> omega_disj

theorem T5M_spec {h t : ℕ} (hh : 2 ≤ h) :
    (t = 0 ∧ T5M h t = 1) ∨ (t = 1 ∧ T5M h t = h) ∨ (t = 2 ∧ T5M h t = -1) ∨
      (t = 2 * h ∧ T5M h t = ((h / 2 : ℕ) : ℤ)) ∨
      (3 ≤ t ∧ t ≠ 2 * h ∧ t % 2 = 1 ∧ T5M h t = (((t + 1) / 2 : ℕ) : ℤ)) ∨
      (3 ≤ t ∧ t ≠ 2 * h ∧ t % 2 = 0 ∧ T5M h t = (((h - t / 2 : ℕ)) : ℤ)) := by
  unfold T5M; split_ifs <;> omega_disj

theorem T5_valid {h : ℕ} (hh : 4 ≤ h) (heven : h % 2 = 0) :
    WalkValid h (T5Y h) (T5M h) (T5des h) where
  Y_le t ht := by
    have := T5v_spec (by omega) ht; have := half_spec (p := 2 * h + 1) (by omega) (T5v h t)
    unfold T5Y; omega
  Y_inj t ht t' ht' e := by
    have := T5v_spec (by omega) ht; have := T5v_spec (by omega) ht'
    have := half_spec (p := 2 * h + 1) (by omega) (T5v h t)
    have := half_spec (p := 2 * h + 1) (by omega) (T5v h t')
    unfold T5Y at e; omega
  step t ht := by
    have := T5v_spec (by omega) ht.le; have := T5v_spec (by omega) (show t + 1 ≤ 2 * h by omega)
    have := half_spec (p := 2 * h + 1) (by omega) (T5v h t)
    have := half_spec (p := 2 * h + 1) (by omega) (T5v h (t + 1))
    have := T5M_spec (h := h) (t := t) (by omega : 2 ≤ h); unfold StepRel T5Y; omega
  wrap := by
    have := T5v_spec (by omega) (le_refl (2 * h))
    have := T5v_spec (h := h) (t := 0) (by omega) (by omega)
    have := half_spec (p := 2 * h + 1) (by omega) (T5v h (2 * h))
    have := half_spec (p := 2 * h + 1) (by omega) (T5v h 0)
    have := T5M_spec (h := h) (t := 2 * h) (by omega : 2 ≤ h); unfold StepRel T5Y; omega
  M_le t ht := by have := T5M_spec (h := h) (t := t) (by omega : 2 ≤ h); omega
  des_pos t ht hd := by
    have := T5M_spec (h := h) (t := t) (by omega : 2 ≤ h); unfold T5des at hd; omega
  des_inj t ht t' ht' hd hd' e := by
    have := T5M_spec (h := h) (t := t) (by omega : 2 ≤ h)
    have := T5M_spec (h := h) (t := t') (by omega : 2 ≤ h)
    unfold T5des at hd hd'; omega
  des_cov j hj1 hj := by
    by_cases h1 : j = 1
    · refine ⟨0, by omega, by unfold T5des; omega, ?_⟩
      have := T5M_spec (h := h) (t := 0) (by omega); omega
    · refine ⟨2 * j - 1, by omega, by unfold T5des; omega, ?_⟩
      have := T5M_spec (h := h) (t := 2 * j - 1) (by omega); omega

/-! ### Template `T6` (`h` even; `β = 2`, arcs `2, 3, 2h - 4` in the order `0, 2, 1`,
modes `iL, iL, oR`) -/

/-- `T6` in `v`-coordinates. -/
def T6v (h t : ℕ) : ℕ :=
  if t < 2 then iL 0 2 t else if t < 2 * h - 2 then oR 5 (2 * h - 4) (t - 2)
  else iL 2 3 (t - (2 * h - 2))

/-- `T6` in `y`-coordinates. -/
def T6Y (h t : ℕ) : ℕ := half (2 * h + 1) (T6v h t)

/-- The moves of `T6`. -/
def T6M (h t : ℕ) : ℤ :=
  if t = 0 then -(h : ℤ) else if t = 1 then ((h / 2 + 1 : ℕ) : ℤ)
  else if t = 2 * h - 3 then (h : ℤ) - 1 else if t = 2 * h - 2 then 1
  else if t = 2 * h - 1 then h else if t = 2 * h then (h : ℤ) - 1
  else if t % 2 = 0 then (((h + 1 - t / 2 : ℕ)) : ℤ) else ((((t - 1) / 2 : ℕ)) : ℤ)

/-- Designated times of `T6`. -/
def T6des (h t : ℕ) : Prop := (2 ≤ t ∧ t ≤ 2 * h - 4 ∧ t % 2 = 0) ∨ t = 3 ∨ t = 5

instance (h : ℕ) : DecidablePred (T6des h) := fun _ => by unfold T6des; infer_instance

theorem T6v_spec {h t : ℕ} (hh : 4 ≤ h) (ht : t ≤ 2 * h) :
    (t < 2 ∧ T6v h t = t) ∨
      (2 ≤ t ∧ t < 2 * h - 2 ∧ t % 2 = 1 ∧ T6v h t = 5 + (2 * h - 3 - t) / 2) ∨
      (2 ≤ t ∧ t < 2 * h - 2 ∧ t % 2 = 0 ∧ T6v h t = 2 * h - (2 * h - 3 - t) / 2) ∨
      (2 * h - 2 ≤ t ∧ t % 2 = 0 ∧ T6v h t + h = t / 2 + 3) ∨ (t = 2 * h - 1 ∧ T6v h t = 4) := by
  unfold T6v iL oR zz; split_ifs <;> omega_disj

theorem T6M_spec {h t : ℕ} (hh : 4 ≤ h) (ht : t ≤ 2 * h) :
    (t = 0 ∧ T6M h t = -(h : ℤ)) ∨ (t = 1 ∧ T6M h t = ((h / 2 + 1 : ℕ) : ℤ)) ∨
      (t = 2 * h - 3 ∧ T6M h t = (h : ℤ) - 1) ∨ (t = 2 * h - 2 ∧ T6M h t = 1) ∨
      (t = 2 * h - 1 ∧ T6M h t = h) ∨ (t = 2 * h ∧ T6M h t = (h : ℤ) - 1) ∨
      (2 ≤ t ∧ t < 2 * h - 3 ∧ t % 2 = 0 ∧ T6M h t = (((h + 1 - t / 2 : ℕ)) : ℤ)) ∨
      (2 ≤ t ∧ t < 2 * h - 3 ∧ t % 2 = 1 ∧ T6M h t = ((((t - 1) / 2 : ℕ)) : ℤ)) := by
  unfold T6M; split_ifs <;> omega_disj

theorem T6_valid {h : ℕ} (hh : 6 ≤ h) (heven : h % 2 = 0) :
    WalkValid h (T6Y h) (T6M h) (T6des h) where
  Y_le t ht := by
    have := T6v_spec (by omega) ht; have := half_spec (p := 2 * h + 1) (by omega) (T6v h t)
    unfold T6Y; omega
  Y_inj t ht t' ht' e := by
    have := T6v_spec (by omega) ht; have := T6v_spec (by omega) ht'
    have := half_spec (p := 2 * h + 1) (by omega) (T6v h t)
    have := half_spec (p := 2 * h + 1) (by omega) (T6v h t')
    unfold T6Y at e; omega
  step t ht := by
    have := T6v_spec (by omega) ht.le; have := T6v_spec (by omega) (show t + 1 ≤ 2 * h by omega)
    have := half_spec (p := 2 * h + 1) (by omega) (T6v h t)
    have := half_spec (p := 2 * h + 1) (by omega) (T6v h (t + 1))
    have := T6M_spec (h := h) (t := t) (by omega : 4 ≤ h) (by omega); unfold StepRel T6Y; omega
  wrap := by
    have := T6v_spec (by omega) (le_refl (2 * h))
    have := T6v_spec (h := h) (t := 0) (by omega) (by omega)
    have := half_spec (p := 2 * h + 1) (by omega) (T6v h (2 * h))
    have := half_spec (p := 2 * h + 1) (by omega) (T6v h 0)
    have := T6M_spec (h := h) (t := 2 * h) (by omega : 4 ≤ h) (by omega); unfold StepRel T6Y; omega
  M_le t ht := by have := T6M_spec (h := h) (t := t) (by omega : 4 ≤ h) (by omega); omega
  des_pos t ht hd := by
    have := T6M_spec (h := h) (t := t) (by omega : 4 ≤ h) (by omega); unfold T6des at hd; omega
  des_inj t ht t' ht' hd hd' e := by
    have := T6M_spec (h := h) (t := t) (by omega : 4 ≤ h) (by omega)
    have := T6M_spec (h := h) (t := t') (by omega : 4 ≤ h) (by omega)
    unfold T6des at hd hd'; omega
  des_cov j hj1 hj := by
    by_cases h1 : j = 1
    · refine ⟨3, by omega, by unfold T6des; omega, ?_⟩
      have := T6M_spec (h := h) (t := 3) (by omega) (by omega); omega
    by_cases h2 : j = 2
    · refine ⟨5, by omega, by unfold T6des; omega, ?_⟩
      have := T6M_spec (h := h) (t := 5) (by omega) (by omega); omega
    · refine ⟨2 * (h + 1 - j), by omega, by unfold T6des; omega, ?_⟩
      have := T6M_spec (h := h) (t := 2 * (h + 1 - j)) (by omega) (by omega); omega

/-! ### Template `TC` (`β = 1/2`, arcs `h - 1, h + 2`, modes `iR, oR`) -/

/-- `TC` in `v`-coordinates. -/
def TCv (h t : ℕ) : ℕ := if t < h - 1 then iR 0 (h - 1) t else oR (h - 1) (h + 2) (t - (h - 1))

/-- `TC` in `y`-coordinates. -/
def TCY (h t : ℕ) : ℕ := dbl (2 * h + 1) (TCv h t)

/-- The moves of `TC`. -/
def TCM (h t : ℕ) : ℤ :=
  if t = h - 2 then 1 else if t = 2 * h then -2
  else if t < h - 2 then
    (if t % 2 = 0 then
      (if 2 * (h - 2 - t) ≤ h then -(2 * (((h - 2 - t : ℕ)) : ℤ))
        else 2 * (h : ℤ) + 1 - 2 * (((h - 2 - t : ℕ)) : ℤ))
    else
      (if 2 * (h - 2 - t) ≤ h then 2 * (((h - 2 - t : ℕ)) : ℤ)
        else 2 * (((h - 2 - t : ℕ)) : ℤ) - (2 * h + 1)))
  else
    (if t % 2 = 0 then
      (if 2 * (t + 2 - h) ≤ h then 2 * (((t + 2 - h : ℕ)) : ℤ)
        else 2 * (((t + 2 - h : ℕ)) : ℤ) - (2 * h + 1))
    else
      (if 2 * (t + 2 - h) ≤ h then -(2 * (((t + 2 - h : ℕ)) : ℤ))
        else 2 * (h : ℤ) + 1 - 2 * (((t + 2 - h : ℕ)) : ℤ)))

/-- Designated times of `TC`: exactly the positive moves. -/
def TCdes (h t : ℕ) : Prop := 0 < TCM h t

instance (h : ℕ) : DecidablePred (TCdes h) := fun _ => by unfold TCdes; infer_instance

theorem TCv_spec {h t : ℕ} (hh : 3 ≤ h) (ht : t ≤ 2 * h) :
    (t < h - 1 ∧ t % 2 = 0 ∧ TCv h t = h - 2 - t / 2) ∨
      (t < h - 1 ∧ t % 2 = 1 ∧ TCv h t = t / 2) ∨
      (h - 1 ≤ t ∧ t % 2 = 0 ∧ TCv h t = 2 * h - 1 - t / 2) ∨
      (h - 1 ≤ t ∧ t % 2 = 1 ∧ TCv h t = h + (t + 1) / 2) := by
  unfold TCv iR oR zz; split_ifs <;> omega_disj

theorem TCM_spec {h t : ℕ} (hh : 3 ≤ h) (ht : t ≤ 2 * h) :
    (t = h - 2 ∧ TCM h t = 1) ∨ (t = 2 * h ∧ TCM h t = -2) ∨
      (t < h - 2 ∧ t % 2 = 0 ∧ 2 * (h - 2 - t) ≤ h ∧ TCM h t = -(2 * ((h : ℤ) - 2 - t))) ∨
      (t < h - 2 ∧ t % 2 = 0 ∧ h < 2 * (h - 2 - t) ∧
        TCM h t = 2 * (h : ℤ) + 1 - 2 * ((h : ℤ) - 2 - t)) ∨
      (t < h - 2 ∧ t % 2 = 1 ∧ 2 * (h - 2 - t) ≤ h ∧ TCM h t = 2 * ((h : ℤ) - 2 - t)) ∨
      (t < h - 2 ∧ t % 2 = 1 ∧ h < 2 * (h - 2 - t) ∧
        TCM h t = 2 * ((h : ℤ) - 2 - t) - (2 * h + 1)) ∨
      (h - 2 < t ∧ t < 2 * h ∧ t % 2 = 0 ∧ 2 * (t + 2 - h) ≤ h ∧
        TCM h t = 2 * ((t : ℤ) + 2 - h)) ∨
      (h - 2 < t ∧ t < 2 * h ∧ t % 2 = 0 ∧ h < 2 * (t + 2 - h) ∧
        TCM h t = 2 * ((t : ℤ) + 2 - h) - (2 * h + 1)) ∨
      (h - 2 < t ∧ t < 2 * h ∧ t % 2 = 1 ∧ 2 * (t + 2 - h) ≤ h ∧
        TCM h t = -(2 * ((t : ℤ) + 2 - h))) ∨
      (h - 2 < t ∧ t < 2 * h ∧ t % 2 = 1 ∧ h < 2 * (t + 2 - h) ∧
        TCM h t = 2 * (h : ℤ) + 1 - 2 * ((t : ℤ) + 2 - h)) := by
  unfold TCM; split_ifs <;> omega_disj

/-- Witness times for the positive moves of `TC`. -/
def TCpos (h j : ℕ) : ℕ :=
  if j = 1 then h - 2
  else if j % 2 = 0 then (if (h + j / 2) % 2 = 0 then h - 2 + j / 2 else h - 2 - j / 2)
  else if j % 4 = 1 then (j - 5) / 2 else 2 * h - 2 - (j - 1) / 2

/-- Witness times for the negative moves `-j` (`j ≥ 4`) of `TC`. -/
def TCneg (h j : ℕ) : ℕ :=
  if j % 2 = 0 then (if (h + j / 2) % 2 = 1 then h - 2 + j / 2 else h - 2 - j / 2)
  else if j % 4 = 3 then (j - 5) / 2 else 2 * h - 2 - (j - 1) / 2

theorem TCM_TCpos {h j : ℕ} (hh : 5 ≤ h) (hj1 : 1 ≤ j) (hj : j ≤ h) :
    TCpos h j ≤ 2 * h ∧ TCM h (TCpos h j) = j := by
  have hle : TCpos h j ≤ 2 * h := by unfold TCpos; split_ifs <;> omega
  obtain ⟨t, ht⟩ : ∃ t, TCpos h j = t := ⟨_, rfl⟩
  rw [ht] at hle ⊢
  have := TCM_spec (h := h) (t := t) (by omega) hle
  unfold TCpos at ht
  refine ⟨hle, ?_⟩
  split_ifs at ht <;> omega

theorem TCM_TCneg {h j : ℕ} (hh : 5 ≤ h) (hj1 : 4 ≤ j) (hj : j ≤ h) :
    TCneg h j ≤ 2 * h ∧ TCM h (TCneg h j) = -(j : ℤ) := by
  have hle : TCneg h j ≤ 2 * h := by unfold TCneg; split_ifs <;> omega
  obtain ⟨t, ht⟩ : ∃ t, TCneg h j = t := ⟨_, rfl⟩
  rw [ht] at hle ⊢
  have := TCM_spec (h := h) (t := t) (by omega) hle
  unfold TCneg at ht
  refine ⟨hle, ?_⟩
  split_ifs at ht <;> omega

/-- Away from `-1` and `-2`, the moves of `TC` are pairwise distinct. -/
theorem TCM_inj {h t t' : ℕ} (hh : 5 ≤ h) (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (e : TCM h t = TCM h t') (h1 : TCM h t ≠ -1) (h2 : TCM h t ≠ -2) : t = t' := by
  have := TCM_spec (h := h) (t := t) (by omega) (by omega)
  have := TCM_spec (h := h) (t := t') (by omega) (by omega)
  omega

theorem TC_valid {h : ℕ} (hh : 5 ≤ h) : WalkValid h (TCY h) (TCM h) (TCdes h) where
  Y_le t ht := by
    have := TCv_spec (by omega) ht; have := dbl_lt (p := 2 * h + 1) (v := TCv h t) (by omega)
    unfold TCY; omega
  Y_inj t ht t' ht' e := by
    have := TCv_spec (by omega) ht; have := TCv_spec (by omega) ht'
    have := dbl_spec (2 * h + 1) (TCv h t)
    have := dbl_spec (2 * h + 1) (TCv h t')
    unfold TCY at e; omega
  step t ht := by
    have := TCv_spec (by omega) ht.le; have := TCv_spec (by omega) (show t + 1 ≤ 2 * h by omega)
    have := dbl_spec (2 * h + 1) (TCv h t)
    have := dbl_spec (2 * h + 1) (TCv h (t + 1))
    have := TCM_spec (h := h) (t := t) (by omega : 3 ≤ h) (by omega); unfold StepRel TCY; omega
  wrap := by
    have := TCv_spec (by omega) (le_refl (2 * h))
    have := TCv_spec (h := h) (t := 0) (by omega) (by omega)
    have := dbl_spec (2 * h + 1) (TCv h (2 * h))
    have := dbl_spec (2 * h + 1) (TCv h 0)
    have := TCM_spec (h := h) (t := 2 * h) (by omega : 3 ≤ h) (by omega); unfold StepRel TCY; omega
  M_le t ht := by have := TCM_spec (h := h) (t := t) (by omega : 3 ≤ h) (by omega); omega
  des_pos t _ hd := hd
  des_inj t ht t' ht' hd _ e := TCM_inj hh ht ht' e (by unfold TCdes at hd; omega)
    (by unfold TCdes at hd; omega)
  des_cov j hj1 hj := by
    obtain ⟨h1, h2⟩ := TCM_TCpos hh hj1 hj
    exact ⟨TCpos h j, h1, by unfold TCdes; omega, h2⟩

end AutoMath.OpenDiscovery.SquareFree
