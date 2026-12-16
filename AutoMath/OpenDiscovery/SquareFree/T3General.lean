import AutoMath.OpenDiscovery.SquareFree.Lifts

/-!
# The `T3` walk on `ZMod m` for every odd `m`

Let `m = 2k + 1` with `k ≥ 1` (no primality needed). The frozen zig-zag map `ThreeQ.T3 k` is a
single `m`-cycle on `[0, 2k]` (`ThreeQ.T3_orbit`, `ThreeQ.T3_iterate_ret`). Here we

* transport it to `ZMod m` (`T3Z`) and conjugate it by `x ↦ λ x` for any `λ` prime to `m`
  (`walk`), which is again a single `m`-cycle (`walk_orbit`, `walk_ret`);
* compute its moves exactly: `T3 k x ≡ x + mv k x (mod m)`, where the multiset of the `m`
  moves `mv k x` is `{1, …, k} ∪ {-1, …, -(k-1)} ∪ {1, k}` (`map_mv_range`);
* prove **Lemma O**: for `1 ≤ μ ≤ k` the conjugated moves `± λ μ` fold to the same row
  `fold m (λ μ)` with opposite orientations (`lemmaO`);
* prove the **Anchor Lemma**: for a row `u` prime to `m`, `u' = fold m (2u)` is a different row
  prime to `m`, and the two scalings `λ = 2u` and `λ = m - 2u` send the `+k` move to row `u` (with
  backward resp. forward orientation) and the `+1` move to row `u'` (`anchor`).
-/

namespace AutoMath.OpenDiscovery.SquareFree

open Finset ThreeQ

variable {k : ℕ}

/-! ### The move of `T3` at each point -/

/-- The signed move of `T3 k` at `x ∈ [0, 2k]`, as an integer in `[-(k-1), k]`. -/
def mv (k x : ℕ) : ℤ :=
  if x ≤ k then
    if 2 * x < k then (k : ℤ) - 2 * x
    else if x = (k + 1) / 2 then k
    else (k : ℤ) + 1 - 2 * x
  else if 2 * x ≤ 3 * k then 3 * (k : ℤ) + 1 - 2 * x
  else if x < 2 * k then 3 * (k : ℤ) - 2 * x
  else 1

theorem T3_eq_add_mv {x : ℕ} (hx : x ≤ 2 * k) :
    ∃ c : ℤ, (T3 k x : ℤ) = x + mv k x + (2 * k + 1) * c := by
  unfold T3 mv
  split_ifs <;> first | exact ⟨0, by omega⟩ | exact ⟨-1, by omega⟩

theorem natCast_T3 {x : ℕ} (hx : x ≤ 2 * k) :
    ((T3 k x : ℕ) : ZMod (2 * k + 1)) = x + (mv k x : ZMod (2 * k + 1)) := by
  obtain ⟨c, hc⟩ := T3_eq_add_mv hx
  have hq : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
  have h := congrArg (Int.cast : ℤ → ZMod (2 * k + 1)) hc
  push_cast at h hq
  rw [hq, zero_mul, add_zero] at h
  exact h

theorem mv_ne_zero (hk : 1 ≤ k) (x : ℕ) : mv k x ≠ 0 := by
  unfold mv
  split_ifs <;> omega

theorem mv_mem (hk : 1 ≤ k) {x : ℕ} (hx : x ≤ 2 * k) : 1 - (k : ℤ) ≤ mv k x ∧ mv k x ≤ k := by
  unfold mv
  split_ifs <;> omega

theorem mv_jump (hk : 1 ≤ k) : mv k ((k + 1) / 2) = k := by
  unfold mv
  split_ifs <;> omega

theorem mv_last (hk : 1 ≤ k) : mv k (2 * k) = 1 := by
  unfold mv
  split_ifs <;> omega

/-- The points other than the two extra moves (`+k` at `(k + 1) / 2` and `+1` at `2k`). -/
def regular (k : ℕ) : Finset ℕ :=
  (range (2 * k + 1)).filter fun x => x ≠ (k + 1) / 2 ∧ x ≠ 2 * k

theorem mem_regular {x : ℕ} : x ∈ regular k ↔ x < 2 * k + 1 ∧ x ≠ (k + 1) / 2 ∧ x ≠ 2 * k := by
  simp only [regular, mem_filter, mem_range]

theorem mv_injOn : Set.InjOn (mv k) (regular k : Set ℕ) := by
  intro x hx y hy h
  rw [mem_coe, mem_regular] at hx hy
  unfold mv at h
  split_ifs at h <;> omega

/-- The moves `+1, …, +k` and `-1, …, -(k-1)`, each once. -/
def moveSet (k : ℕ) : Finset ℤ :=
  (Icc 1 k).image (fun j : ℕ => (j : ℤ)) ∪ (Icc 1 (k - 1)).image (fun j : ℕ => -(j : ℤ))

theorem mem_moveSet {v : ℤ} :
    v ∈ moveSet k ↔ (∃ j : ℕ, (1 ≤ j ∧ j ≤ k) ∧ (j : ℤ) = v) ∨
      ∃ j : ℕ, (1 ≤ j ∧ j ≤ k - 1) ∧ -(j : ℤ) = v := by
  simp only [moveSet, mem_union, mem_image, mem_Icc]

theorem image_mv_regular (hk : 1 ≤ k) : (regular k).image (mv k) = moveSet k := by
  ext v
  rw [mem_image, mem_moveSet]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_regular] at hx
    have h1 := mv_ne_zero hk x
    have h2 := mv_mem hk (x := x) (by omega)
    rcases Int.eq_nat_or_neg (mv k x) with ⟨j, hj | hj⟩
    · exact Or.inl ⟨j, ⟨by omega, by omega⟩, hj.symm⟩
    · exact Or.inr ⟨j, ⟨by omega, by omega⟩, hj.symm⟩
  · rintro (⟨j, ⟨hj1, hj⟩, rfl⟩ | ⟨j, ⟨hj1, hj⟩, rfl⟩)
    · refine ⟨if (k - j) % 2 = 0 then (k - j) / 2 else (3 * k + 1 - j) / 2, ?_, ?_⟩
      · rw [mem_regular]
        split_ifs <;> omega
      · unfold mv
        split_ifs <;> omega
    · refine ⟨if (k + 1 + j) % 2 = 0 then (k + 1 + j) / 2 else (3 * k + j) / 2, ?_, ?_⟩
      · rw [mem_regular]
        split_ifs <;> omega
      · unfold mv
        split_ifs <;> omega

/-- **The move multiset of `T3 k`.** Its `2k + 1` moves are `+1, …, +k` and `-1, …, -(k-1)`
once each, together with the two extra moves `+k` and `+1`. -/
theorem map_mv_range (hk : 1 ≤ k) :
    (range (2 * k + 1)).val.map (mv k) =
      (k : ℤ) ::ₘ (1 : ℤ) ::ₘ (moveSet k).val := by
  have hsplit : range (2 * k + 1) = insert ((k + 1) / 2) (insert (2 * k) (regular k)) := by
    ext x
    simp only [mem_range, mem_insert, mem_regular]
    omega
  have h1 : (k + 1) / 2 ∉ insert (2 * k) (regular k) := by
    simp only [mem_insert, mem_regular]
    omega
  have h2 : 2 * k ∉ regular k := by
    simp only [mem_regular]
    omega
  rw [hsplit, insert_val_of_notMem h1, insert_val_of_notMem h2, Multiset.map_cons,
    Multiset.map_cons, mv_jump hk, mv_last hk, ← image_mv_regular hk,
    image_val_of_injOn mv_injOn]

/-! ### The walk on `ZMod m` and its conjugates -/

/-- `T3 k` as a map of `ZMod (2k + 1)`. -/
def T3Z (k : ℕ) (z : ZMod (2 * k + 1)) : ZMod (2 * k + 1) := (T3 k z.val : ℕ)

/-- The conjugate `z ↦ λ · T3 (λ⁻¹ z)` of the walk by the scaling `x ↦ λ x`. -/
def walk (k : ℕ) (lam : ZMod (2 * k + 1)) (z : ZMod (2 * k + 1)) : ZMod (2 * k + 1) :=
  lam * T3Z k (lam⁻¹ * z)

theorem T3Z_iterate (hk : 1 ≤ k) (t : ℕ) :
    (T3Z k)^[t] 0 = (((T3 k)^[t] 0 : ℕ) : ZMod (2 * k + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T3Z, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by have := T3_iterate_le hk t; omega)]

theorem walk_iterate {lam : ℕ} (hlam : Nat.Coprime lam (2 * k + 1)) (t : ℕ)
    (z : ZMod (2 * k + 1)) :
    (walk k lam)^[t] z = lam * (T3Z k)^[t] ((lam : ZMod (2 * k + 1))⁻¹ * z) := by
  have hinv := ZMod.coe_mul_inv_eq_one lam hlam
  induction t generalizing z with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, ← mul_assoc, hinv, one_mul]
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, walk, ← mul_assoc,
      mul_comm ((lam : ZMod (2 * k + 1))⁻¹), hinv, one_mul]

theorem walk_iterate_zero {lam : ℕ} (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) (t : ℕ) :
    (walk k lam)^[t] 0 = lam * (((T3 k)^[t] 0 : ℕ) : ZMod (2 * k + 1)) := by
  rw [walk_iterate hlam, mul_zero, T3Z_iterate hk]

/-- **Walk conjugation (orbit).** For `λ` prime to `m`, the conjugated walk visits all of
`ZMod m` in its first `m` steps from `0`. -/
theorem walk_orbit {lam : ℕ} (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1))
    (r : ZMod (2 * k + 1)) : ∃ t < 2 * k + 1, (walk k lam)^[t] 0 = r := by
  have hinv := ZMod.coe_mul_inv_eq_one lam hlam
  have hv : ((lam : ZMod (2 * k + 1))⁻¹ * r).val ≤ 2 * k := Nat.le_of_lt_succ (ZMod.val_lt _)
  obtain ⟨t, ht, hxt⟩ := T3_orbit hk hv
  refine ⟨t, ht, ?_⟩
  rw [walk_iterate_zero hk hlam, hxt, ZMod.natCast_zmod_val, ← mul_assoc, hinv, one_mul]

/-- **Walk conjugation (return).** The conjugated walk returns to `0` after `m` steps. -/
theorem walk_ret {lam : ℕ} (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) :
    (walk k lam)^[2 * k + 1] 0 = 0 := by
  rw [walk_iterate_zero hk hlam, T3_iterate_ret hk, Nat.cast_zero, mul_zero]

/-- The moves of the conjugated walk are the `λ`-multiples of the moves of `T3 k`. -/
theorem walk_sub {lam : ℕ} (hlam : Nat.Coprime lam (2 * k + 1)) (z : ZMod (2 * k + 1)) :
    walk k lam z - z =
      lam * (mv k ((lam : ZMod (2 * k + 1))⁻¹ * z).val : ZMod (2 * k + 1)) := by
  have hinv := ZMod.coe_mul_inv_eq_one lam hlam
  rw [walk, T3Z, natCast_T3 (Nat.le_of_lt_succ (ZMod.val_lt _)), ZMod.natCast_zmod_val, mul_add,
    ← mul_assoc, hinv, one_mul, add_sub_cancel_left]

/-! ### Lemma O -/

theorem fold_mod (m x : ℕ) : fold m (x % m) = fold m x := by
  rw [fold, fold, Nat.mod_mod]

theorem fold_val_natCast (x : ℕ) : fold (2 * k + 1) ((x : ZMod (2 * k + 1)).val) =
    fold (2 * k + 1) x := by
  rw [ZMod.val_natCast, fold_mod]

theorem fold_val_neg (z : ZMod (2 * k + 1)) :
    fold (2 * k + 1) (-z).val = fold (2 * k + 1) z.val := by
  apply fold_congr
  right
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem natCast_mul_ne_zero {lam μ : ℕ} (hlam : Nat.Coprime lam (2 * k + 1)) (hμ1 : 1 ≤ μ)
    (hμ : μ ≤ k) : ((lam * μ : ℕ) : ZMod (2 * k + 1)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) (hlam.symm.dvd_of_dvd_mul_left h)
  omega

/-- **Lemma O (opposite orientation).** For `λ` prime to `m = 2k + 1` and `1 ≤ μ ≤ k`, the
residues of `+λμ` and `-λμ` fold to the same row `fold m (λμ) ∈ [1, k]`, and exactly one of them
lies in `[1, k]` (forward orientation), the other in `[k + 1, 2k]` (backward orientation). -/
theorem lemmaO {lam μ : ℕ} (hlam : Nat.Coprime lam (2 * k + 1)) (hμ1 : 1 ≤ μ) (hμ : μ ≤ k) :
    let z : ZMod (2 * k + 1) := ((lam * μ : ℕ) : ZMod (2 * k + 1))
    fold (2 * k + 1) z.val = fold (2 * k + 1) (lam * μ) ∧
      fold (2 * k + 1) (-z).val = fold (2 * k + 1) (lam * μ) ∧
      1 ≤ fold (2 * k + 1) (lam * μ) ∧ fold (2 * k + 1) (lam * μ) ≤ k ∧
      1 ≤ z.val ∧ (-z).val = 2 * k + 1 - z.val ∧ (z.val ≤ k ↔ ¬ (-z).val ≤ k) := by
  intro z
  have hz : z ≠ 0 := natCast_mul_ne_zero hlam hμ1 hμ
  have hlt : z.val < 2 * k + 1 := ZMod.val_lt z
  have hpos : z.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hneg : (-z).val = 2 * k + 1 - z.val := by simp only [ZMod.neg_val, hz, ↓reduceIte]
  have hfold := fold_val_natCast (k := k) (lam * μ)
  have hfle := fold_le (m := 2 * k + 1) ⟨k, rfl⟩ (lam * μ)
  have hf1 : 1 ≤ fold (2 * k + 1) (lam * μ) := by
    rw [← hfold]
    refine one_le_fold (by omega) fun hd => hpos ?_
    exact Nat.eq_zero_of_dvd_of_lt hd hlt
  refine ⟨hfold, (fold_val_neg z).trans hfold, hf1, by simpa using hfle, by omega, hneg, ?_⟩
  rw [hneg]
  omega

/-! ### The Anchor Lemma -/

theorem fold_two_mul_row {u : ℕ} (hu : u ≤ k) :
    fold (2 * k + 1) (2 * u) = min (2 * u) (2 * k + 1 - 2 * u) := by
  rw [fold, Nat.mod_eq_of_lt (by omega)]

theorem coprime_two_mul_row {u : ℕ} (hcop : Nat.Coprime u (2 * k + 1)) :
    Nat.Coprime (2 * u) (2 * k + 1) :=
  Nat.coprime_mul_iff_left.mpr ⟨by
    rw [show 2 * k + 1 = 1 + k * 2 by ring]
    exact (Nat.coprime_add_mul_right_right 2 1 k).mpr (Nat.coprime_one_right 2), hcop⟩

theorem coprime_sub_two_mul_row {u : ℕ} (hu : u ≤ k) (hcop : Nat.Coprime u (2 * k + 1)) :
    Nat.Coprime (2 * k + 1 - 2 * u) (2 * k + 1) := by
  have h := coprime_bwdLift_iff (m := 2 * k + 1) (y := 2 * u) (c := 1) (by omega) le_rfl
  rw [bwdLift, one_mul] at h
  exact h.mpr (coprime_two_mul_row hcop)

/-- `2u · k ≡ -u (mod 2k + 1)`. -/
theorem two_mul_row_mul_mod {u : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ k) :
    2 * u * k % (2 * k + 1) = 2 * k + 1 - u := by
  have e : 2 * u * k = bwdLift (2 * k + 1) u u := by
    rw [bwdLift, show u * (2 * k + 1) = 2 * u * k + u by ring]
    omega
  rw [e, bwdLift_mod hu1 (by omega) hu1]

/-- `(2k + 1 - 2u) · k ≡ u (mod 2k + 1)`. -/
theorem sub_two_mul_row_mul_mod {u : ℕ} (hu : u ≤ k) :
    (2 * k + 1 - 2 * u) * k % (2 * k + 1) = u := by
  obtain ⟨t, rfl⟩ : ∃ t, k = u + t := ⟨k - u, by omega⟩
  rw [show 2 * (u + t) + 1 - 2 * u = 2 * t + 1 by omega,
    show (2 * t + 1) * (u + t) = u + t * (2 * (u + t) + 1) by ring, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega)]

/-- **Anchor Lemma.** Let `m = 2k + 1 ≥ 5` and let `u ∈ [1, k]` be prime to `m`; put
`u' = fold m (2u)`. Then `u' ≠ u`, `u'` is a row prime to `m`, and both `λ = 2u` and
`λ = m - 2u` are prime to `m` with `fold m (λ k) = u` and `fold m λ = u'`. The `+k` move
`λ k` has residue `m - u > k` (backward) for `λ = 2u` and residue `u ≤ k` (forward) for
`λ = m - 2u`. -/
theorem anchor (hk : 2 ≤ k) {u : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ k)
    (hcop : Nat.Coprime u (2 * k + 1)) :
    u ≠ fold (2 * k + 1) (2 * u) ∧
      1 ≤ fold (2 * k + 1) (2 * u) ∧ fold (2 * k + 1) (2 * u) ≤ k ∧
      Nat.Coprime (fold (2 * k + 1) (2 * u)) (2 * k + 1) ∧
      -- `λ = 2u`: backward orientation of the `+k` move on row `u`
      Nat.Coprime (2 * u) (2 * k + 1) ∧
      fold (2 * k + 1) (2 * u * k) = u ∧
      2 * u * k % (2 * k + 1) = 2 * k + 1 - u ∧ k < 2 * k + 1 - u ∧
      -- `λ = m - 2u`: forward orientation of the `+k` move on row `u`
      Nat.Coprime (2 * k + 1 - 2 * u) (2 * k + 1) ∧
      fold (2 * k + 1) ((2 * k + 1 - 2 * u) * k) = u ∧
      fold (2 * k + 1) (2 * k + 1 - 2 * u) = fold (2 * k + 1) (2 * u) ∧
      (2 * k + 1 - 2 * u) * k % (2 * k + 1) = u := by
  have hf := fold_two_mul_row hu
  have h2 := two_mul_row_mul_mod hu1 hu
  have h3 := sub_two_mul_row_mul_mod hu
  have hc2 := coprime_two_mul_row hcop
  have hc3 := coprime_sub_two_mul_row hu hcop
  refine ⟨?_, by omega, by omega, ?_, hc2, ?_, h2, by omega, hc3, ?_, ?_, h3⟩
  · intro h
    have h3u : 2 * k + 1 = 3 * u := by omega
    have := Nat.Coprime.eq_one_of_dvd hcop (h3u ▸ Dvd.intro_left 3 rfl)
    omega
  · rcases le_total (2 * u) (2 * k + 1 - 2 * u) with h | h
    · rw [hf, min_eq_left h]
      exact hc2
    · rw [hf, min_eq_right h]
      exact hc3
  · rw [← fold_mod, h2, fold, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [← fold_mod, h3, fold, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hf, fold, Nat.mod_eq_of_lt (by omega)]
    omega

end AutoMath.OpenDiscovery.SquareFree
