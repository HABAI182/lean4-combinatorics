import AutoMath.OpenDiscovery.AllOdd.Dispatch

/-!
# `INTRO(9)` on `D(q)`: the base family `9 q`, `q ≥ 23` prime

For a prime `q = 2k + 1 ≥ 23` the base `D(q)` has no blocks, so every row of `[1, k]` is free.
`INTRO(9)` (`P = 9`, `p = 3`, `N = 3`, `K = 4`, `g = 2`) is run with

* the anchor pair `u = 1`, `u₂ = fold q 2 = 2`;
* an M-row `v ∈ [4, 11]` with `v q⁻¹ ≡ 4 (mod 9)` (`TABLE[9]`, `exists_mBlockP_nine`: three
  forward and two backward lifts of `v`);
* the two `G`-blocks fixed by the free unit rows `3` and `6` (certificate `E ≥ g`), so that
  row `u₂` only fills plain slots: two slots of each orientation plus one extra slot, and the
  extra slots of the two blocks have opposite orientations.

Persistence (`introP_preserve_small`) then gives `Inv_P(9 q)` with prime-power spare-safety: the
spares are two forward lifts of the unit row `3`, differing by `δ q` with `1 ≤ δ ≤ 4`.

## Main results

* `exists_selSpec_nine` — the selection of `INTRO(9)` on a base without used rows.
* `exists_nine_class` — an M-row in the class `4` of `TABLE[9]` among `4, …, 11`.
* `pbase_nine_ge_23` — `PBase (3 ^ 2 * q)` for every prime `q ≥ 23`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-- The fixers of the two `G`-blocks of `INTRO(9)`: the unit rows `3` and `6`. -/
def nineFixer (i : ℕ) : Option ℕ := if i = 0 then some 3 else if i = 1 then some 6 else none

/-- The block receiving the extra of a unit: `6 ↦ 1`, everything else `↦ 0`. -/
def nineβ (t : ℕ) : ℕ := if t = 6 then 1 else 0

/-- **The selection of `INTRO(9)`** on a decomposition of `T_{2k+1}` none of whose rows
`1, …, k` is used: anchor `u = 1`, `u₂ = 2`, M-row `v ∉ {1, 2, 3, 6}` with an M-block using at
most three forward and two backward lifts, `g = 2` blocks fixed by the units `3` and `6`. -/
theorem exists_selSpec_nine {k : ℕ} {Hol : ℕ → Prop} (D : PDecomp (2 * k + 1) Hol)
    (hk : 6 ≤ k) (hpm : ¬ 3 ∣ 2 * k + 1) (hnone : ∀ y, 1 ≤ y → y ≤ k → ¬ D.Uses y)
    {v : ℕ} (hv1 : 1 ≤ v) (hvk : v ≤ k) (hvu : v ≠ 1) (hvu2 : v ≠ 2) (hv3 : v ≠ 3)
    (hv6 : v ≠ 6) {R Sf Sb : Finset ℕ} (hRc : R.card ≤ 2) (hRp : ∀ z ∈ R, ¬ 3 ∣ z)
    (hR2 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts (2 * k + 1) (3 ^ 2) 2 →
      z' ∈ lifts (2 * k + 1) (3 ^ 2) 2 → z = z')
    (hSf : Sf.card ≤ 3) (hSb : Sb.card ≤ 2) :
    ∃ S : SelData, SelSpec k 3 2 D R Sf Sb S ∧ S.u = 1 ∧ S.u2 = 2 ∧ S.v = v ∧ S.g = 2 := by
  classical
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hmk : (2 * k + 1 - 1) / 2 = k := by omega
  have hV : ∀ o : Bool, 4 ≤ (valIdx (3 ^ 2) o).card := fun o => card_valIdx_ge (3 ^ 2) o
  -- row `u = 1`
  have hfu : ∀ o : Bool, ∃ f : ℕ → ℕ,
      (∀ j < 2, ValidC (3 ^ 2) o (f j) ∧ ¬ liftO (2 * k + 1) 1 o (f j) ∈ R) ∧
      (∀ j j', j < 2 → j' < 2 → f j = f j' → j = j') ∧
      ∀ c, ValidC (3 ^ 2) o c → ¬ liftO (2 * k + 1) 1 o c ∈ R → 3 ∣ liftO (2 * k + 1) 1 o c →
        ∃ j < 2, f j = c := by
    intro o
    refine exists_row_fill o (fun c => liftO (2 * k + 1) 1 o c ∈ R)
      ((card_le_card (t := mandC (2 * k + 1) (3 ^ 2) 3 1 o) fun c hc => ?_).trans ?_) ?_
    · obtain ⟨h1, -, h2⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨h1, h2⟩
    · exact card_mandC_le (N := 3) Nat.prime_three (by norm_num) (by decide) hpm (by omega) o
    · have h1 : ((valIdx (3 ^ 2) o).filter (fun c => liftO (2 * k + 1) 1 o c ∈ R)).card ≤ 2 :=
        (card_hitC_le hm le_rfl (by omega) R o).trans hRc
      have h2 := hV o
      omega
  choose fu hfu using hfu
  -- row `v`
  have hfv : ∀ o : Bool, ∃ f : ℕ → ℕ,
      (∀ j < 2, ValidC (3 ^ 2) o (f j) ∧ ¬ f j ∈ (if o then Sf else Sb)) ∧
      (∀ j j', j < 2 → j' < 2 → f j = f j' → j = j') ∧
      ∀ c, ValidC (3 ^ 2) o c → ¬ c ∈ (if o then Sf else Sb) → 3 ∣ liftO (2 * k + 1) v o c →
        ∃ j < 2, f j = c := by
    intro o
    refine exists_row_fill o (fun c => c ∈ (if o then Sf else Sb))
      ((card_le_card (t := mandC (2 * k + 1) (3 ^ 2) 3 v o) fun c hc => ?_).trans ?_) ?_
    · obtain ⟨h1, -, h2⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨h1, h2⟩
    · exact card_mandC_le (N := 3) Nat.prime_three (by norm_num) (by decide) hpm (by omega) o
    · have h1 : ((valIdx (3 ^ 2) o).filter (· ∈ (if o then Sf else Sb))).card ≤
          (if o then Sf else Sb).card := card_le_card (fun c hc => (mem_filter.mp hc).2)
      have h2 : (valIdx (3 ^ 2) o).card = 4 + if o then 1 else 0 := card_valIdx (3 ^ 2) o
      cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega
  choose fv hfv using hfv
  -- row `u₂ = 2`: two plain slots and one extra slot per orientation
  have hod : oriAt k (2 * k + 1 - 2 * 1) (2 * k) ≠ oriAt k (2 * 1) (2 * k) :=
    oriAt_last_ne (by omega) le_rfl (by omega)
  set FF : Bool → Finset ℕ := fun o => (range 2).filter (fun i =>
    oriAt k (if i < 1 then 2 * k + 1 - 2 * 1 else 2 * 1) (2 * k) = o ∧ nineFixer i ≠ none)
    with hFF
  set PSo : Bool → Finset ℕ := fun o => range 2 ∪ (FF o).image (2 + ·) with hPSo
  set A : Bool → Finset ℕ := fun o =>
    (valIdx (3 ^ 2) o).filter (fun c => ¬ liftO (2 * k + 1) 2 o c ∈ R) with hA
  have hf2 : ∀ o : Bool, ∃ f : ℕ → ℕ, (∀ j ∈ PSo o, f j ∈ A o) ∧ Set.InjOn f (PSo o) ∧
      ∀ c ∈ mandC (2 * k + 1) (3 ^ 2) 3 2 o, ∃ j ∈ PSo o, f j = c := by
    intro o
    have hF1 : (FF o).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨ha0, ha1, -⟩ := mem_filter.mp ha
      obtain ⟨hb0, hb1, -⟩ := mem_filter.mp hb
      have ha2 := mem_range.mp ha0
      have hb2 := mem_range.mp hb0
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · rfl
      · simp only [zero_lt_one, lt_self_iff_false, ↓reduceIte] at ha1 hb1
        exact absurd (ha1.trans hb1.symm) hod
      · simp only [zero_lt_one, lt_self_iff_false, ↓reduceIte] at ha1 hb1
        exact absurd (hb1.trans ha1.symm) hod
      · rfl
    have hP3 : (PSo o).card ≤ 3 := by
      have h1 := card_union_le (range 2) ((FF o).image (2 + ·))
      have h2 := card_image_le (s := FF o) (f := (2 + ·))
      rw [card_range] at h1
      change (range 2 ∪ (FF o).image (2 + ·)).card ≤ 3
      omega
    have hP2 : 2 ≤ (PSo o).card := by
      have := card_le_card (show range 2 ⊆ PSo o from subset_union_left)
      rwa [card_range] at this
    have hA3 : 3 ≤ (A o).card := by
      have h1 : ((valIdx (3 ^ 2) o).filter (fun c => liftO (2 * k + 1) 2 o c ∈ R)).card ≤ 1 :=
        card_hitC_le_one hm (by norm_num) (by omega) hR2 o
      have h2 := card_filter_add_card_filter_not (s := valIdx (3 ^ 2) o)
        (p := fun c => liftO (2 * k + 1) 2 o c ∈ R)
      have h3 := hV o
      change 3 ≤ ((valIdx (3 ^ 2) o).filter (fun c => ¬ liftO (2 * k + 1) 2 o c ∈ R)).card
      omega
    have hM : (mandC (2 * k + 1) (3 ^ 2) 3 2 o).card ≤ 2 :=
      card_mandC_le (N := 3) Nat.prime_three (by norm_num) (by decide) hpm (by omega) o
    exact exists_fill (fun c hc => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hc
        exact mem_filter.mpr ⟨h1, fun h => hRp _ h h2⟩) (by omega) (by omega)
  choose f2 hf2 using hf2
  -- units
  have hunit : ∀ κ, ∃ (om : Bool) (mj mn : ℕ → ℕ) (xa xb : ℕ),
      κ ≤ 2 * k + 1 → UnitSel (2 * k + 1) (3 ^ 2) 3 2 κ om mj mn xa xb := fun κ =>
    exists_unitSel (N := 3) Nat.prime_three (by norm_num) (by decide) hpm (by norm_num) κ
  choose omaj maj mnr exA exB hU using hunit
  have hkap : ∀ y, y ≤ k → kapOf D y ≤ 2 * k + 1 := fun y hy => by
    have := kapOf_le D (m := 2 * k + 1) (y := y) (by omega)
    omega
  set S : SelData := SelData.mk 2 1 1 2 v (kapOf D) (kapOf D) nineβ nineFixer fu f2
    (fun _ _ => 0) (fun _ _ => 0) fv maj mnr omaj exA exB with hS
  refine ⟨S, ?_, rfl, rfl, rfl, rfl⟩
  have hnU : ∀ o, 2 * S.nU o = 2 := fun o => by cases o <;> rfl
  have hFB : ∀ o i, i ∈ S.FB k o → False := fun o i hi => by
    obtain ⟨hi, hn, -⟩ := mem_filter.mp hi
    have hi2 : i < 2 := mem_range.mp hi
    change (if i = 0 then some 3 else if i = 1 then some 6 else none) = none at hn
    split_ifs at hn with h0 h1
    omega
  have hcard1 : ∀ t, 1 ≤ t → t ≤ k → t ≠ 1 → t ≠ 2 → t ≠ v →
      ((Icc 1 k).filter (fun y => S.IsUnit k y ∧ S.key y = t)).card = 1 := by
    intro t ht1 htk htu htu2 htv
    rw [card_eq_one]
    refine ⟨t, ext fun y => ?_⟩
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, hy⟩
      rwa [show S.key y = y from kapOf_unused D (hnone y h1 h2)] at hy
    · rintro rfl
      exact ⟨⟨ht1, htk⟩, ⟨ht1, htk, htu, htu2, htv⟩, kapOf_unused D (hnone y ht1 htk)⟩
  refine ⟨by omega,
    Nat.prime_three,
    by norm_num,
    by norm_num,
    hpm,
    le_rfl,
    (show 1 ≤ k by omega),
    Nat.coprime_one_left _,
    (fold_eq_self (x := 2 * 1) (by omega)).symm,
    hnone 1 le_rfl (by omega),
    hnone 2 (by norm_num) (by omega),
    hv1,
    hvk,
    hnone v hv1 hvk,
    hvu,
    hvu2,
    by norm_num,
    by norm_num,
    fun o j hj => (hfu o).1 j (by rw [hnU o] at hj; exact hj),
    fun o j j' hj hj' h => (hfu o).2.1 j j' (by rw [hnU o] at hj; exact hj)
      (by rw [hnU o] at hj'; exact hj') h,
    fun o c hc hpc => by
      obtain ⟨j, hj, h⟩ := (hfu o).2.2 c hc (fun h => hRp _ h hpc) hpc
      exact ⟨j, by rw [hnU o]; exact hj, h⟩,
    fun o j hj => by
      obtain ⟨h1, h2⟩ := mem_filter.mp ((hf2 o).1 j hj)
      exact ⟨mem_valIdx.mp h1, h2⟩,
    fun o j j' hj hj' h => (hf2 o).2.1 hj hj' h,
    fun o c hc hpc => (hf2 o).2.2 c (mem_filter.mpr ⟨mem_valIdx.mpr hc, hpc⟩),
    fun o i hi => (hFB o i hi).elim,
    fun o i hi => (hFB o i hi).elim,
    fun o i _ hi => (hFB o i hi).elim,
    fun o i _ hi => (hFB o i hi).elim,
    fun o i _ hi => (hFB o i hi).elim,
    fun o i _ hi => (hFB o i hi).elim,
    fun o i _ hi => (hFB o i hi).elim,
    fun o i hi => (hFB o i hi).elim,
    fun o i hi => (hfv o).1 i hi,
    fun o i i' hi hi' h => (hfv o).2.1 i i' hi hi' h,
    fun o c hc hS hpc => (hfv o).2.2 c hc hS hpc,
    fun y hy i hi => (hU _ (hkap y hy.2.1)).1 i hi,
    fun y hy i i' hi hi' h => (hU _ (hkap y hy.2.1)).2.1 i i' hi hi' h,
    fun y hy c hc hb => (hU _ (hkap y hy.2.1)).2.2.1 c hc hb,
    fun y hy i hi => (hU _ (hkap y hy.2.1)).2.2.2.1 i hi,
    fun y hy i i' hi hi' h => (hU _ (hkap y hy.2.1)).2.2.2.2.1 i i' hi hi' h,
    fun y hy c hc hb => (hU _ (hkap y hy.2.1)).2.2.2.2.2.1 c hc hb,
    fun y hy => (hU _ (hkap y hy.2.1)).2.2.2.2.2.2.1,
    fun y hy => (hU _ (hkap y hy.2.1)).2.2.2.2.2.2.2.1,
    fun y hy => (hU _ (hkap y hy.2.1)).2.2.2.2.2.2.2.2,
    fun i r => kapOf_used D i r,
    fun y hy => kapOf_unused D hy,
    fun i r r' => (kapOf_used D i r).trans (kapOf_used D i r').symm,
    fun _ _ _ _ h => h,
    fun t => by
      change (if t = 6 then 1 else 0) < 2
      split_ifs <;> norm_num,
    fun i t h => by
      change (if i = 0 then some 3 else if i = 1 then some 6 else none) = some t at h
      change (if t = 6 then 1 else 0) = i
      split_ifs at h with h0 h1
      · cases h; rw [h0]; rfl
      · cases h; rw [h1]; rfl,
    fun i t hi h => by
      change (if i = 0 then some 3 else if i = 1 then some 6 else none) = some t at h
      split_ifs at h with h0 h1
      · cases h
        rw [hcard1 3 (by norm_num) (by omega) (by norm_num) (by norm_num) (Ne.symm hv3)]
        norm_num
      · cases h
        rw [hcard1 6 (by norm_num) hk (by norm_num) (by norm_num) (Ne.symm hv6)]
        norm_num⟩

/-- **An M-row for `P = 9`.** For `3 ∤ n` some `v ∈ [4, 11]`, `v ≠ 6`, has `v n⁻¹ ≡ 4 (mod 9)`. -/
theorem exists_nine_class (n : ℕ) (hn : ¬ 3 ∣ n) :
    ∃ v : ℕ, 4 ≤ v ∧ v ≤ 11 ∧ v ≠ 6 ∧ (v : ZMod 9) * (n : ZMod 9)⁻¹ = 4 := by
  have hcop : Nat.Coprime n 9 :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn).symm
  have hinv : (n : ZMod 9) * (n : ZMod 9)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one n hcop
  have hc : (n : ZMod 9) = ((n % 9 : ℕ) : ZMod 9) := (ZMod.natCast_mod n 9).symm
  suffices h : ∃ v : ℕ, 4 ≤ v ∧ v ≤ 11 ∧ v ≠ 6 ∧ (v : ZMod 9) = 4 * ((n % 9 : ℕ) : ZMod 9) by
    obtain ⟨v, h1, h2, h3, h4⟩ := h
    refine ⟨v, h1, h2, h3, ?_⟩
    rw [h4, ← hc, mul_assoc, hinv, mul_one]
  have : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases this with h | h | h | h | h | h <;> rw [h]
  · exact ⟨4, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨10, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by decide⟩

/-- **`INTRO(9)` on `D(q)`**: `PBase (9 q)` for every prime `q ≥ 23`. -/
theorem pbase_nine_ge_23 (q : ℕ) (hq : q.Prime) (h23 : 23 ≤ q) : PBase (3 ^ 2 * q) := by
  classical
  obtain ⟨k, rfl⟩ := hq.odd_of_ne_two (by omega)
  have hk : 11 ≤ k := by omega
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hpm : ¬ 3 ∣ 2 * k + 1 := not_dvd_prime Nat.prime_three hq (by omega)
  have hfold : fold (2 * k + 1) (2 * 1) = 2 := fold_eq_self (by omega)
  have hF : ∀ y, 1 ≤ y → y ≤ k → (primeDecomp (2 * k + 1) hq).IsFree y := fun y h1 h2 =>
    primeDecomp_isFree hq h1 (by omega)
  -- the base `Inv_P(q)`: anchor `1`, spare `3`
  let I : InvP (2 * k + 1) :=
    { decomp := primeDecomp (2 * k + 1) hq
      u := 1
      v := 3
      g? := none
      hu := hF 1 le_rfl (by omega)
      hu' := by rw [hfold]; exact hF 2 (by norm_num) (by omega)
      huu' := by rw [hfold]; norm_num
      hv := hF 3 (by norm_num) (by omega)
      hvu := by norm_num
      hvu' := by rw [hfold]; norm_num
      hg := fun _ hg => by cases hg
      hsafe := spareSafe_of_spareSafeP (spareSafeP_of_lt_eleven none ⟨by norm_num, by norm_num⟩) }
  set D := PDecomp.ofDecomp I.decomp with hD
  have hnoneI : ∀ y, 1 ≤ y → y ≤ k → ¬ I.decomp.Uses y := fun y h1 h2 h =>
    (hF y h1 h2).2.2 (Decomp.mem_used.mpr h)
  have hnone : ∀ y, 1 ≤ y → y ≤ k → ¬ D.Uses y := hnoneI
  -- the M-row and its M-block
  obtain ⟨v, hv4, hv11, hv6, hw⟩ := exists_nine_class (2 * k + 1) hpm
  have hvcop : Nat.Coprime v (2 * k + 1) := coprime_of_isFree (hF v (by omega) (by omega))
  have hcop9 : Nat.Coprime 9 (2 * k + 1) :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hpm)
  obtain ⟨BM, Sf, Sb, hBM, hSf, hSb⟩ := exists_mBlockP_nine (2 * k + 1) v hm hcop9 (by omega)
    (by omega) hvcop (Or.inl hw)
  -- the reserved anchor pair
  obtain ⟨hA1, hA2, hpA1, hpA2, -, -, -⟩ := persist_anchor (m := 2 * k + 1) (p := 3) (e := 2) hm
    (by omega) Nat.prime_three (by norm_num) hpm (by norm_num) (by norm_num) (u := 1) le_rfl
    (by omega) (Nat.coprime_one_left _)
  rw [hfold] at hA2
  set a := anchorLift (2 * k + 1) 3 1 with ha
  set a₂ := fold (3 ^ 2 * (2 * k + 1)) (2 * a) with ha₂
  set R : Finset ℕ := {a, a₂} with hR
  have hRp : ∀ z ∈ R, ¬ 3 ∣ z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hpA1
    · rw [mem_singleton.mp hz]; exact hpA2
  have hR2 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts (2 * k + 1) (3 ^ 2) 2 →
      z' ∈ lifts (2 * k + 1) (3 ^ 2) 2 → z = z' := by
    have hnot : a ∉ lifts (2 * k + 1) (3 ^ 2) 2 := fun h =>
      ne_of_mem_lifts hm le_rfl (by omega) (by norm_num) (by omega) (by norm_num) hA1 h rfl
    intro z hz z' hz' h h'
    rcases mem_insert.mp hz with rfl | hz
    · exact absurd h hnot
    rcases mem_insert.mp hz' with rfl | hz'
    · exact absurd h' hnot
    rw [mem_singleton.mp hz, mem_singleton.mp hz']
  obtain ⟨S, H, hSu, hSu2, hSv, hSg⟩ := exists_selSpec_nine D (by omega) hpm hnone
    (v := v) (Sf := Sf) (Sb := Sb) (by omega) (by omega) (by omega) (by omega) (by omega) hv6
    card_le_two hRp hR2 hSf.le hSb.le
  rw [← hSv] at hBM
  obtain ⟨J, -, hJ⟩ := introP_preserve_small I H hSu (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) hBM (by rw [hSg]; norm_num) (by norm_num) (y := 3)
    ⟨by norm_num, by omega, by rw [hSu]; norm_num, by rw [hSu2]; norm_num, by rw [hSv]; omega⟩
    (hnoneI 3 (by norm_num) (by omega))
  exact ⟨J, hJ⟩

end AutoMath.OpenDiscovery.AllOdd
