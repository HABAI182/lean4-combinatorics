import AutoMath.OpenDiscovery.SquareFree.Invariant

/-!
# Bases for `Inv_SF`

This file provides `Inv_SF(m₀)` (`Nonempty (InvSF m₀)`) for every base `m₀` of the
square-free classification:

* `invSF_prime` — `D(q)` for a prime `q ≥ 7`: no blocks, anchor `(q - 1) / 2, 1`, spare `2`;
* `invSF_five_mul` — `D(5q)`, `q ≥ 11` prime: `INTRO(5)` on `D(q)`;
* `invSF_three_mul` — `D(3q)`, `q ≥ 13` prime;
* `invSF_fifteen_mul`, `invSF_twentyone_mul` — `D(15q)`, `D(21q)`, `q ≥ 11` prime: `INTRO(5)`,
  `INTRO(7)` on `D(3q)`;
* `invSF_35`, `invSF_105` — finite tables.

For `D(3q)` we use the decomposition of `T_{3q}` from the frozen `Constructive.lean` (the big
block `qBlock k b` of size `q = 2k + 1` and the block `{q, q mod 3, q mod 3 + 3}`), packaged as
`decomp3`. Its arc lengths below `k - 1` that are prime to `3` are `q mod 3`, `q mod 3 + 3` and
possibly `q mod 3 + 6` (`free3_of_small`). So for `k ≥ 43` the anchor `10, 20`, the spare
`3 - q mod 3`, and M-rows in `[15, 29]` (`INTRO(5)`) and `[21, 41]` (`INTRO(7)`) in any
prescribed class are free (`chk_large`). For the 17 primes `17 ≤ q ≤ 83`, explicit rows are
checked by `decide` (`Chk3`, `Chk15`, `Chk21`).

The remaining bases are finite tables `D(35)`, `D(39)`, `D(69)`, `D(105)`, `D(165)`, `D(195)`,
`D(231)`, `D(273)`. A list of lists is checked by the decidable predicate `SeedOK` (each list is
a good block via `GoodL`, coverage of non-units, pairwise disjointness), and `seedDecomp`
turns it into a `Decomp`. `D(69)` serves `21 · 23` through `INTRO(7)` with M-row `2`.
-/

namespace AutoMath.OpenDiscovery.SquareFree

open Finset

/-! ### Seed tables: a decidable checker -/

/-- The successor `r ↦ (r + L[r]) mod |L|` of the projected walk of a list block. -/
def nxtL (L : List ℕ) (r : ℕ) : ℕ := (r + L.getD r 0) % L.length

/-- The first `t` positions of the projected walk from `r`. -/
def orbitL (L : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | t + 1, r => r :: orbitL L t (nxtL L r)

/-- Decidable conditions making the list `L` a good block of `T_n`. -/
def GoodL (n : ℕ) (L : List ℕ) : Prop :=
  0 < L.length ∧ L.length ∣ n ∧ (∀ s ∈ L, 1 ≤ s ∧ s ≤ (n - 1) / 2) ∧ L.Nodup ∧
    (orbitL L L.length 0).Nodup ∧ (nxtL L)^[L.length] 0 = 0 ∧ Nat.gcd L.sum n = L.length

instance (n : ℕ) (L : List ℕ) : Decidable (GoodL n L) := by unfold GoodL; infer_instance

/-- The block of `T_n` with arc lengths `L`. -/
def blockL (n : ℕ) (L : List ℕ) (h : 0 < L.length ∧ L.length ∣ n) : Block n where
  d := L.length
  neZero := ⟨by omega⟩
  dvd := h.2
  step := fun r => L.getD r.val 0

theorem length_orbitL (L : List ℕ) : ∀ t r, (orbitL L t r).length = t
  | 0, _ => rfl
  | t + 1, r => by simp [orbitL, length_orbitL L t]

theorem getElem_orbitL (L : List ℕ) : ∀ t r i (hi : i < (orbitL L t r).length),
    (orbitL L t r)[i] = (nxtL L)^[i] r
  | 0, _, i, hi => by simp [orbitL] at hi
  | t + 1, r, 0, _ => rfl
  | t + 1, r, i + 1, hi => by
    simp only [orbitL, List.getElem_cons_succ, Function.iterate_succ_apply]
    exact getElem_orbitL L t _ i _

theorem getD_of_lt {L : List ℕ} {i : ℕ} (hi : i < L.length) : L.getD i 0 = L[i] := by
  simp [List.getD, hi]

theorem sum_range_getD : ∀ L : List ℕ, ∑ i ∈ range L.length, L.getD i 0 = L.sum
  | [] => rfl
  | a :: L => by
    rw [List.length_cons, sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_range_getD L]
    omega

theorem sum_zmod_val {d : ℕ} [NeZero d] (f : ℕ → ℕ) :
    ∑ r : ZMod d, f r.val = ∑ i ∈ range d, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective (fun r : ZMod d => (⟨r.val, ZMod.val_lt r⟩ : Fin d)) ?_ _ _
    fun _ => rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r r' h => ZMod.val_injective d (Fin.mk.inj h), by simp [ZMod.card]⟩

theorem nxtL_lt {L : List ℕ} (h : 0 < L.length) (r : ℕ) : nxtL L r < L.length :=
  Nat.mod_lt _ h

theorem goodL_sound {n : ℕ} {L : List ℕ} (hL : GoodL n L) :
    (blockL n L ⟨hL.1, hL.2.1⟩).Good := by
  obtain ⟨hpos, hdvd, hmem, hnd, hond, hret, hgcd⟩ := hL
  set B := blockL n L ⟨hpos, hdvd⟩ with hB
  have hstep : ∀ r : ZMod B.d, B.step r = L[r.val]'(ZMod.val_lt r) := fun r =>
    getD_of_lt (ZMod.val_lt r)
  have hiter : ∀ t, B.tau^[t] 0 = (((nxtL L)^[t] 0 : ℕ) : ZMod B.d) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, nxtL]
      have hlt : (nxtL L)^[t] 0 < L.length := by
        rcases t with _ | t
        · simpa using hpos
        · rw [Function.iterate_succ_apply']; exact nxtL_lt hpos _
      generalize (nxtL L)^[t] 0 = x at hlt ⊢
      change ((x : ℕ) : ZMod L.length) + ((L.getD ((x : ℕ) : ZMod L.length).val 0 : ℕ) :
        ZMod L.length) = (((x + L.getD x 0) % L.length : ℕ) : ZMod L.length)
      rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_mod, Nat.cast_add]
  refine ⟨fun r => ?_, fun r r' h => ?_, fun r => ?_, ?_, ?_⟩
  · rw [hstep, mem_Icc]
    exact hmem _ (List.getElem_mem _)
  · rw [hstep, hstep] at h
    exact ZMod.val_injective _ ((List.Nodup.getElem_inj_iff hnd).mp h)
  · -- the orbit list is a permutation of `range d`
    have hsub : (orbitL L L.length 0).toFinset ⊆ range L.length := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      rw [getElem_orbitL, mem_range]
      rcases i with _ | i
      · simpa using hpos
      · rw [Function.iterate_succ_apply']; exact nxtL_lt hpos _
    have heq : (orbitL L L.length 0).toFinset = range L.length :=
      eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hond, length_orbitL, card_range])
    have hr : r.val ∈ (orbitL L L.length 0).toFinset := by
      rw [heq, mem_range]; exact ZMod.val_lt r
    obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hr)
    rw [length_orbitL] at hi
    refine ⟨i, hi, ?_⟩
    rw [hiter, ← getElem_orbitL L L.length 0 i (by rw [length_orbitL]; exact hi), hx]
    exact ZMod.natCast_zmod_val r
  · change B.tau^[L.length] 0 = 0
    rw [hiter, hret, Nat.cast_zero]
  · have : NeZero L.length := ⟨by omega⟩
    change Nat.gcd (∑ r : ZMod L.length, L.getD r.val 0) n = L.length
    rw [sum_zmod_val (fun i => L.getD i 0), sum_range_getD, hgcd]


/-- Decidable conditions making a list of lists a decomposition of `T_n`: good blocks, every
non-unit of `[1, (n - 1) / 2]` covered, pairwise disjoint. -/
def SeedOK (n : ℕ) (Ls : List (List ℕ)) : Prop :=
  (∀ L ∈ Ls, GoodL n L) ∧
    (∀ a ∈ List.range ((n - 1) / 2 + 1), 1 ≤ a → Nat.gcd a n ≠ 1 → ∃ L ∈ Ls, a ∈ L) ∧
    Ls.flatten.Nodup

instance (n : ℕ) (Ls : List (List ℕ)) : Decidable (SeedOK n Ls) := by
  unfold SeedOK; infer_instance

theorem eq_of_mem_of_flatten_nodup {Ls : List (List ℕ)} (h : Ls.flatten.Nodup) {L L' : List ℕ}
    (hL : L ∈ Ls) (hL' : L' ∈ Ls) {a : ℕ} (ha : a ∈ L) (ha' : a ∈ L') : L = L' := by
  by_contra hne
  exact (List.nodup_flatten.mp h).2.forall hL hL' hne ha ha'

theorem step_mem_blockL {n : ℕ} {L : List ℕ} (h : 0 < L.length ∧ L.length ∣ n)
    (r : ZMod (blockL n L h).d) : (blockL n L h).step r ∈ L := by
  change L.getD r.val 0 ∈ L
  rw [getD_of_lt (ZMod.val_lt r)]
  exact List.getElem_mem _

/-- The decomposition of `T_n` given by a checked list of blocks. -/
def seedDecomp (n : ℕ) (Ls : List (List ℕ)) (h : SeedOK n Ls) : Decomp n where
  ι := {L // L ∈ Ls}
  blk i := blockL n i.1 ⟨(h.1 i.1 i.2).1, (h.1 i.1 i.2).2.1⟩
  good i := goodL_sound (h.1 i.1 i.2)
  cov a ha hc := by
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
    obtain ⟨L, hL, haL⟩ := h.2.1 a (List.mem_range.mpr (by omega)) ha1 hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haL
    refine ⟨⟨L, hL⟩, (i : ZMod L.length), ?_⟩
    change L.getD ((i : ℕ) : ZMod L.length).val 0 = L[i]
    rw [ZMod.val_natCast_of_lt hi, getD_of_lt hi]
  disj i i' r r' hr := Subtype.ext (eq_of_mem_of_flatten_nodup h.2.2 i.2 i'.2
    (step_mem_blockL _ r) (hr ▸ step_mem_blockL _ r'))

theorem seedDecomp_isFree {n : ℕ} {Ls : List (List ℕ)} (h : SeedOK n Ls) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ (n - 1) / 2) (hy : y ∉ Ls.flatten) :
    (seedDecomp n Ls h).IsFree y := by
  refine Decomp.isFree_iff.mpr ⟨hy1, hy2, ?_⟩
  rintro ⟨i, r, hr⟩
  exact hy (List.mem_flatten.mpr ⟨i.1, i.2,
    hr ▸ step_mem_blockL ⟨(h.1 i.1 i.2).1, (h.1 i.1 i.2).2.1⟩ r⟩)

/-- A free row of a seed table (decidable). -/
def FreeL (n : ℕ) (Ls : List (List ℕ)) (y : ℕ) : Prop := 1 ≤ y ∧ y ≤ (n - 1) / 2 ∧ y ∉ Ls.flatten

instance (n : ℕ) (Ls : List (List ℕ)) (y : ℕ) : Decidable (FreeL n Ls y) := by
  unfold FreeL; infer_instance

/-- Decidable data for `Inv_SF(n)` on a seed table: anchor `u`, spare `v ∈ [1, 10]`. -/
def SeedInv (n : ℕ) (Ls : List (List ℕ)) (u v : ℕ) : Prop :=
  SeedOK n Ls ∧ FreeL n Ls u ∧ FreeL n Ls (fold n (2 * u)) ∧ FreeL n Ls v ∧ v ≠ u ∧
    v ≠ fold n (2 * u) ∧ v < 11

instance (n : ℕ) (Ls : List (List ℕ)) (u v : ℕ) : Decidable (SeedInv n Ls u v) := by
  unfold SeedInv; infer_instance

/-- `Inv_SF` from free rows `u`, `fold m (2u)` and a spare `v ∈ [1, 10]`. -/
theorem invSF_of_free {m : ℕ} (D : Decomp m) {u v : ℕ} (hu : D.IsFree u)
    (hu' : D.IsFree (fold m (2 * u))) (hv : D.IsFree v) (hvu : v ≠ u) (hvu' : v ≠ fold m (2 * u))
    (hv11 : v < 11) : Nonempty (InvSF m) :=
  ⟨⟨D, u, v, none, hu, hu', hv, hvu, hvu', (fun _ h => by cases h),
    spareSafe_of_lt_eleven none ⟨hv.1, hv11⟩⟩⟩

theorem invSF_of_seedInv {n : ℕ} {Ls : List (List ℕ)} {u v : ℕ} (h : SeedInv n Ls u v) :
    Nonempty (InvSF n) := by
  obtain ⟨hok, hu, hu', hv, hvu, hvu', hv11⟩ := h
  exact invSF_of_free (seedDecomp n Ls hok) (seedDecomp_isFree hok hu.1 hu.2.1 hu.2.2)
    (seedDecomp_isFree hok hu'.1 hu'.2.1 hu'.2.2) (seedDecomp_isFree hok hv.1 hv.2.1 hv.2.2)
    hvu hvu' hv11

/-! ### The seed tables -/

/-- Seed table `D(35)`. -/
def seed35 : List (List ℕ) := [
    [15, 11, 12, 8, 16, 5, 10],
    [14, 7, 4, 2, 3]]

/-- Seed table `D(39)`. -/
def seed39 : List (List ℕ) := [
    [18, 3, 17, 12, 7, 11, 6, 14, 15, 5, 16, 9, 10],
    [13, 1, 19]]

/-- Seed table `D(69)`. -/
def seed69 : List (List ℕ) := [
    [6, 16, 14, 12, 21, 19, 28, 3, 24, 11, 9, 30, 34, 15, 13, 22, 20, 18, 27, 25, 29, 33, 31],
    [23, 32, 8]]

/-- Seed table `D(105)`. -/
def seed105 : List (List ℕ) := [
    [20, 48, 6, 3, 35, 8, 9, 7, 32, 18, 23, 21, 40, 33, 27],
    [42, 39, 49, 25, 28, 51, 24, 12, 14, 44, 19, 5, 36, 37, 10],
    [26, 15, 30, 38, 34, 45, 50]]

/-- Seed table `D(165)`. -/
def seed165 : List (List ℕ) := [
    [80, 18, 10, 24, 14, 15, 27, 17, 20, 23, 5],
    [22, 2, 4, 11, 1],
    [81, 79, 25, 75, 73, 74, 69, 12, 68, 63, 6, 62, 57, 52, 56, 51, 46, 50, 45, 40, 44, 39, 34,
      38, 33, 28, 32, 82, 77, 78, 21, 71, 72, 70, 65, 66, 9, 59, 60, 3, 53, 54, 26, 47, 48, 49,
      41, 42, 43, 35, 36, 37, 58, 30, 31],
    [55, 7, 16]]

/-- Seed table `D(195)`. -/
def seed195 : List (List ℕ) := [
    [18, 3, 17, 12, 7, 11, 6, 14, 15, 5, 16, 9, 10],
    [96, 42, 56, 51, 46, 50, 45, 53, 54, 44, 55, 48, 49],
    [23, 34, 27, 28, 36, 21, 22, 30, 25, 29, 24, 32, 33],
    [13, 1, 19],
    [91, 40, 58],
    [20, 26, 38],
    [80, 82, 72, 35, 74, 70, 64, 66, 68, 62, 95, 97, 60, 93, 87, 89, 52, 85, 79, 81, 83, 77, 71,
      73, 75, 69, 63, 65, 67, 61, 94, 57, 59, 92, 86, 88, 90, 84, 41],
    [78, 4, 39, 31, 8]]

/-- Seed table `D(231)`. -/
def seed231 : List (List ℕ) := [
    [112, 37, 38, 7, 29, 14, 30, 21, 34, 28, 24],
    [110, 5, 22, 4, 11, 6, 3],
    [108, 44, 12, 40, 85, 36, 81, 109, 15, 90, 88, 9, 84, 82, 80, 78, 91, 59, 87, 55, 83, 51, 2,
      47, 60, 58, 56, 54, 52, 50, 48, 61, 106, 57, 102, 53, 98, 49, 94, 107, 105, 103, 101, 99,
      97, 18, 93, 76, 27, 72, 100, 68, 96, 64, 31, 75, 73, 71, 69, 67, 65, 63, 92, 74, 42, 70,
      115, 66, 111, 62, 45, 43, 41, 39, 114, 35, 33],
    [77, 17, 8]]

/-- Seed table `D(273)`. -/
def seed273 : List (List ℕ) := [
    [18, 3, 17, 12, 7, 11, 6, 14, 15, 5, 16, 9, 10],
    [57, 42, 56, 51, 46, 50, 45, 53, 54, 44, 55, 48, 49],
    [96, 81, 95, 90, 85, 89, 84, 92, 93, 83, 94, 87, 88],
    [23, 34, 27, 28, 36, 99, 22, 30, 25, 29, 24, 32, 33],
    [62, 73, 66, 67, 75, 60, 61, 69, 64, 68, 63, 71, 72],
    [13, 1, 19],
    [52, 40, 58],
    [91, 79, 97],
    [20, 104, 38],
    [59, 65, 77],
    [119, 121, 111, 35, 113, 70, 103, 105, 107, 101, 134, 136, 21, 132, 126, 128, 130, 124, 118,
      120, 122, 116, 110, 112, 114, 108, 102, 26, 106, 100, 133, 135, 98, 131, 125, 127, 129,
      123, 80],
    [117, 47, 78, 74, 39, 41, 31]]

/-! ### Prime bases `D(q)` -/

/-- The empty decomposition of `T_q`, `q` prime: every row is free. -/
def primeDecomp (q : ℕ) (hq : q.Prime) : Decomp q where
  ι := Empty
  blk i := i.elim
  good i := i.elim
  cov a ha hc := by
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
    refine absurd (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr fun h => ?_)) hc
    have := Nat.le_of_dvd (by omega) h
    omega
  disj i := i.elim

theorem primeDecomp_isFree {q : ℕ} (hq : q.Prime) {y : ℕ} (hy1 : 1 ≤ y)
    (hy2 : y ≤ (q - 1) / 2) : (primeDecomp q hq).IsFree y :=
  Decomp.isFree_iff.mpr ⟨hy1, hy2, fun ⟨i, _⟩ => i.elim⟩

/-- For a prime `q`, `T_q` has a cyclic Hamilton decomposition. -/
theorem exists_cyclicHamDecomp_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ F, IsCyclicHamDecomp q F :=
  (primeDecomp q hq).exists_cyclicHamDecomp (hq.odd_of_ne_two hq2)
    (by have := hq.two_le; have := (hq.odd_of_ne_two hq2); obtain ⟨j, hj⟩ := this; omega)

theorem fold_two_mul_half {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) : fold q (2 * ((q - 1) / 2)) = 1 := by
  obtain ⟨j, rfl⟩ := hq
  rw [fold, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Base `D(q)`, `q ≥ 7` prime.** Anchor `u = (q - 1) / 2`, `u' = 1`, spare `v = 2`. -/
theorem invSF_prime {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) : Nonempty (InvSF q) := by
  have hodd := hq.odd_of_ne_two (by omega)
  have hf := fold_two_mul_half hodd (by omega)
  obtain ⟨j, rfl⟩ := hodd
  refine invSF_of_free (primeDecomp _ hq) (u := (2 * j + 1 - 1) / 2) (v := 2)
    (primeDecomp_isFree hq (by omega) le_rfl)
    (by rw [hf]; exact primeDecomp_isFree hq le_rfl (by omega))
    (primeDecomp_isFree hq (by omega) (by omega)) (by omega) (by omega) (by omega)

/-! ### Residue conditions for the M-rows of `INTRO(5)` and `INTRO(7)` -/

theorem zmod_five {v m : ℕ} (hm : m % 5 ≠ 0) (hv : v % 5 = 4 * m % 5) :
    (v : ZMod 5) * (m : ZMod 5)⁻¹ = 4 := by
  have hc : Nat.Coprime m 5 := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr fun h => hm (Nat.mod_eq_zero_of_dvd h))
  have hv' : (v : ZMod 5) = ((4 * m : ℕ) : ZMod 5) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hv
  rw [hv', Nat.cast_mul, mul_assoc, ZMod.coe_mul_inv_eq_one m hc, mul_one]
  rfl

theorem zmod_seven {v m : ℕ} (hm : m % 7 ≠ 0) (hv : v % 7 = 5 * m % 7) :
    (v : ZMod 7) * (m : ZMod 7)⁻¹ = 5 := by
  have hc : Nat.Coprime m 7 := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
      fun h => hm (Nat.mod_eq_zero_of_dvd h))
  have hv' : (v : ZMod 7) = ((5 * m : ℕ) : ZMod 7) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hv
  rw [hv', Nat.cast_mul, mul_assoc, ZMod.coe_mul_inv_eq_one m hc, mul_one]
  rfl

theorem not_dvd_of_prime_ne {q p : ℕ} (hq : q.Prime) (hp : 1 < p) (hpq : p ≠ q) : ¬ p ∣ q :=
  fun h => hpq ((hq.eq_one_or_self_of_dvd p h).resolve_left (by omega))

/-! ### Base `D(5q)` -/

/-- **Base `D(5q)`, `q ≥ 11` prime**: `INTRO(5)` on `D(q)` with anchor `(q - 1) / 2`, `1`. -/
theorem invSF_five_mul {q : ℕ} (hq : q.Prime) (hq11 : 11 ≤ q) : Nonempty (InvSF (5 * q)) := by
  have hodd := hq.odd_of_ne_two (by omega)
  have hf := fold_two_mul_half hodd (by omega)
  have h5 : q % 5 ≠ 0 := fun h => not_dvd_of_prime_ne hq (by omega) (by omega)
    (Nat.dvd_of_mod_eq_zero h)
  have h5' : ¬ 5 ∣ q := fun h => h5 (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨j, rfl⟩ := hodd
  set D := primeDecomp _ hq
  have hfree : ∀ y, 1 ≤ y → y ≤ j → D.IsFree y := fun y h1 h2 =>
    primeDecomp_isFree hq h1 (by omega)
  have hu : D.IsFree ((2 * j + 1 - 1) / 2) := hfree _ (by omega) (by omega)
  have hu' : D.IsFree (fold (2 * j + 1) (2 * ((2 * j + 1 - 1) / 2))) := by
    rw [hf]; exact hfree 1 le_rfl (by omega)
  have go : ∀ v g, 2 ≤ v → v < j → 2 ≤ g → g < j → g ≠ v → v % 5 = 4 * (2 * j + 1) % 5 →
      Nonempty (InvSF (5 * (2 * j + 1))) := fun v g hv2 hvj hg2 hgj hgv hv5 =>
    intro_five_preserve ⟨j, rfl⟩ (by omega) h5' D hu hu' (hfree v (by omega) (by omega))
      (by omega) (by rw [hf]; omega) (zmod_five h5 hv5) (hfree g (by omega) (by omega))
      (by omega) (by rw [hf]; omega) hgv
  rcases (by omega : (2 * j + 1) % 5 = 1 ∨ (2 * j + 1) % 5 = 2 ∨ (2 * j + 1) % 5 = 3 ∨
      (2 * j + 1) % 5 = 4) with h | h | h | h
  · exact go 4 2 (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
  · exact go 3 2 (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
  · exact go 2 3 le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact go 6 2 (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)

/-! ### Base `D(3q)`: the frozen decomposition of `T_{3q}` -/

open ThreeQ

theorem three_not_dvd {k : ℕ} (hk : 5 ≤ k) (hq : (2 * k + 1).Prime) : (2 * k + 1) % 3 ≠ 0 :=
  fun h => not_dvd_of_prime_ne hq (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)

/-- The decomposition of `T_{3q}` (`q = 2k + 1` prime) from the frozen family: the big block
`qBlock k b` of size `q` and the block `tBlock k = {q, q mod 3, q mod 3 + 3}`. -/
def decomp3 (k : ℕ) (b : Bool) (hk : 5 ≤ k) (hq : (2 * k + 1).Prime)
    (hb : ¬ 3 ∣ ∑ x ∈ range (2 * k + 1), G k b x) : Decomp (3 * (2 * k + 1)) where
  ι := Bool
  blk i := cond i (qBlock k b) (tBlock k)
  good i := by
    cases i
    exacts [tBlock_good hk hq, qBlock_good hk (three_not_dvd hk hq) b hb]
  cov a ha hcop := by
    have h3 := three_not_dvd hk hq
    rw [Finset.mem_Icc, show (3 * (2 * k + 1) - 1) / 2 = 3 * k + 1 by omega] at ha
    by_cases h3a : 3 ∣ a
    · obtain ⟨j, rfl⟩ := h3a
      obtain ⟨x, hx, hGx⟩ := G_hit (k := k) b (j := j) (by omega) (by omega)
      refine ⟨true, (3 * ((x : ℕ) : ZMod (2 * k + 1)) : ZMod (2 * k + 1)), ?_⟩
      change G k b (xr k _) = _
      rw [xr_three_mul h3 (by omega), hGx]
    · have hqa : 2 * k + 1 ∣ a := by
        by_contra hqa
        exact hcop (Nat.Coprime.mul_right
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3a).symm
          ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqa).symm)
      obtain ⟨c, rfl⟩ := hqa
      rcases c with _ | _ | c
      · omega
      · exact ⟨false, 0, by change tStep k 0 = _; rw [tStep_zero]; ring⟩
      · have := Nat.mul_le_mul_left (2 * k + 1) (show 2 ≤ c + 1 + 1 by omega)
        omega
  disj := by
    have h3 := three_not_dvd hk hq
    rintro (_ | _) (_ | _) r r' h
    · rfl
    · change tStep k r = G k b (xr k r') at h
      obtain ⟨h1, h2, h3'⟩ := G_ne hk h3 b (Nat.le_of_lt_succ (xr_lt r'))
      rcases tStep_cases r with e | e | e <;> rw [e] at h
      exacts [(h1 h.symm).elim, (h2 h.symm).elim, (h3' h.symm).elim]
    · change G k b (xr k r) = tStep k r' at h
      obtain ⟨h1, h2, h3'⟩ := G_ne hk h3 b (Nat.le_of_lt_succ (xr_lt r))
      rcases tStep_cases r' with e | e | e <;> rw [e] at h
      exacts [(h1 h).elim, (h2 h).elim, (h3' h).elim]
    · rfl

/-- Decidable freeness of a row in `decomp3`. -/
def Free3 (k : ℕ) (b : Bool) (y : ℕ) : Prop :=
  1 ≤ y ∧ y ≤ 3 * k + 1 ∧ y ≠ 2 * k + 1 ∧ y ≠ (2 * k + 1) % 3 ∧ y ≠ (2 * k + 1) % 3 + 3 ∧
    ∀ x < 2 * k + 1, G k b x ≠ y

instance (k : ℕ) (b : Bool) (y : ℕ) : Decidable (Free3 k b y) := by
  unfold Free3; infer_instance

theorem decomp3_isFree {k : ℕ} {b : Bool} {hk : 5 ≤ k} {hq : (2 * k + 1).Prime}
    {hb : ¬ 3 ∣ ∑ x ∈ range (2 * k + 1), G k b x} {y : ℕ} (hy : Free3 k b y) :
    (decomp3 k b hk hq hb).IsFree y := by
  obtain ⟨hy1, hy2, hyq, hy3, hy3', hG⟩ := hy
  refine Decomp.isFree_iff.mpr ⟨hy1, by omega, ?_⟩
  rintro ⟨(_ | _), r, hr⟩
  · change tStep k r = y at hr
    rcases tStep_cases r with e | e | e <;> rw [e] at hr
    exacts [hyq hr.symm, hy3 hr.symm, hy3' hr.symm]
  · exact hG _ (xr_lt r) hr

/-- Rows below `k - 1` prime to `3`, other than `q mod 3 + {0, 3, 6}`, are free in `decomp3`. -/
theorem free3_of_small {k : ℕ} (hk : 5 ≤ k) (b : Bool) {y : ℕ} (hy1 : 1 ≤ y) (hyk : y + 2 ≤ k)
    (hy3 : y % 3 ≠ 0) (hr : y ≠ (2 * k + 1) % 3) (hr3 : y ≠ (2 * k + 1) % 3 + 3)
    (hr6 : y ≠ (2 * k + 1) % 3 + 6) : Free3 k b y := by
  refine ⟨hy1, by omega, by omega, hr, hr3, fun x hx => ?_⟩
  cases b
  · simp only [G, negArc, Bool.false_eq_true, false_and, ↓reduceIte]
    split_ifs <;> omega
  · simp only [G, negArc, true_and]
    split_ifs <;> omega

theorem exists_flip {k : ℕ} (hk : 8 ≤ k) (h3 : (2 * k + 1) % 3 ≠ 0) :
    ∃ b, ¬ 3 ∣ ∑ x ∈ range (2 * k + 1), G k b x := by
  by_cases h : 3 ∣ ∑ x ∈ range (2 * k + 1), G k false x
  · refine ⟨true, fun h' => ?_⟩
    have := sum_G_flip hk
    omega
  · exact ⟨false, h⟩

/-! #### Checked data for small `q` -/

/-- Decidable data for `Inv_SF(3q)` on `decomp3`. -/
def Chk3 (k : ℕ) (b : Bool) (u v : ℕ) : Prop :=
  ¬ 3 ∣ ∑ x ∈ range (2 * k + 1), G k b x ∧ Free3 k b u ∧
    Free3 k b (fold (3 * (2 * k + 1)) (2 * u)) ∧ Free3 k b v ∧ v ≠ u ∧
    v ≠ fold (3 * (2 * k + 1)) (2 * u) ∧ v < 11

/-- Decidable data for `INTRO(5)` on `decomp3`. -/
def Chk15 (k : ℕ) (b : Bool) (u v g : ℕ) : Prop :=
  ¬ 3 ∣ ∑ x ∈ range (2 * k + 1), G k b x ∧ Free3 k b u ∧
    Free3 k b (fold (3 * (2 * k + 1)) (2 * u)) ∧ Free3 k b v ∧ v ≠ u ∧
    v ≠ fold (3 * (2 * k + 1)) (2 * u) ∧ v % 5 = 4 * (3 * (2 * k + 1)) % 5 ∧ Free3 k b g ∧
    g ≠ u ∧ g ≠ fold (3 * (2 * k + 1)) (2 * u) ∧ g ≠ v

/-- Decidable data for `INTRO(7)` on `decomp3`. -/
def Chk21 (k : ℕ) (b : Bool) (u v : ℕ) : Prop :=
  ¬ 3 ∣ ∑ x ∈ range (2 * k + 1), G k b x ∧ Free3 k b u ∧
    Free3 k b (fold (3 * (2 * k + 1)) (2 * u)) ∧ Free3 k b v ∧ v ≠ u ∧
    v ≠ fold (3 * (2 * k + 1)) (2 * u) ∧ v % 7 = 5 * (3 * (2 * k + 1)) % 7

instance (k : ℕ) (b : Bool) (u v : ℕ) : Decidable (Chk3 k b u v) := by
  unfold Chk3; infer_instance

instance (k : ℕ) (b : Bool) (u v g : ℕ) : Decidable (Chk15 k b u v g) := by
  unfold Chk15; infer_instance

instance (k : ℕ) (b : Bool) (u v : ℕ) : Decidable (Chk21 k b u v) := by
  unfold Chk21; infer_instance

theorem mod_ne_zero_of_prime {k p : ℕ} (hq : (2 * k + 1).Prime) (hp : p.Prime)
    (hp3 : p ≠ 3) (hpq : p ≠ 2 * k + 1) : (3 * (2 * k + 1)) % p ≠ 0 := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h' | h'
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h')
  · exact not_dvd_of_prime_ne hq hp.one_lt hpq h'

theorem inv3_of_chk {k : ℕ} {b : Bool} {u v : ℕ} (hk : 5 ≤ k) (hq : (2 * k + 1).Prime)
    (h : Chk3 k b u v) : Nonempty (InvSF (3 * (2 * k + 1))) := by
  obtain ⟨hb, hu, hu', hv, hvu, hvu', hv11⟩ := h
  exact invSF_of_free (decomp3 k b hk hq hb) (decomp3_isFree hu) (decomp3_isFree hu')
    (decomp3_isFree hv) hvu hvu' hv11

theorem inv15_of_chk {k : ℕ} {b : Bool} {u v g : ℕ} (hk : 5 ≤ k) (hq : (2 * k + 1).Prime)
    (hq5 : 2 * k + 1 ≠ 5) (h : Chk15 k b u v g) : Nonempty (InvSF (5 * (3 * (2 * k + 1)))) := by
  obtain ⟨hb, hu, hu', hv, hvu, hvu', hv5, hg, hgu, hgu', hgv⟩ := h
  have hm5 := mod_ne_zero_of_prime hq Nat.prime_five (by omega) (Ne.symm hq5)
  exact intro_five_preserve (by refine ⟨3 * k + 1, by ring⟩) (by omega)
    (fun h => hm5 (Nat.mod_eq_zero_of_dvd h)) (decomp3 k b hk hq hb) (decomp3_isFree hu)
    (decomp3_isFree hu') (decomp3_isFree hv) hvu hvu' (zmod_five hm5 hv5) (decomp3_isFree hg)
    hgu hgu' hgv

theorem inv21_of_chk {k : ℕ} {b : Bool} {u v : ℕ} (hk : 5 ≤ k) (hq : (2 * k + 1).Prime)
    (hq7 : 2 * k + 1 ≠ 7) (h : Chk21 k b u v) : Nonempty (InvSF (7 * (3 * (2 * k + 1)))) := by
  obtain ⟨hb, hu, hu', hv, hvu, hvu', hv7⟩ := h
  have hm7 := mod_ne_zero_of_prime hq (by decide : Nat.Prime 7) (by omega) (Ne.symm hq7)
  exact intro_seven_preserve (by refine ⟨3 * k + 1, by ring⟩) (by omega)
    (fun h => hm7 (Nat.mod_eq_zero_of_dvd h)) (decomp3 k b hk hq hb) (decomp3_isFree hu)
    (decomp3_isFree hu') (decomp3_isFree hv) hvu hvu' (zmod_seven hm7 hv7)

/-! #### Large `q`: explicit rows -/

theorem fold_small {m x : ℕ} (hx : 2 * x < m) : fold m x = x := by
  rw [fold, Nat.mod_eq_of_lt (by omega)]
  omega

/-- For `k ≥ 43`, every needed row is below `k - 1`: anchor `10, 20`, spare `3 - q mod 3`, and
M-rows `15 + ((6a + 10) mod 15)` (`INTRO(5)`) and `21 + ((15a + 7) mod 21)` (`INTRO(7)`). -/
theorem chk_large {k : ℕ} (hk : 43 ≤ k) (hq : (2 * k + 1).Prime) (b : Bool)
    (hb : ¬ 3 ∣ ∑ x ∈ range (2 * k + 1), G k b x) :
    Chk3 k b 10 (3 - (2 * k + 1) % 3) ∧
    Chk15 k b 10 (15 + (6 * (4 * (3 * (2 * k + 1)) % 5) + 10) % 15) (3 - (2 * k + 1) % 3) ∧
    Chk21 k b 10 (21 + (15 * (5 * (3 * (2 * k + 1)) % 7) + 7) % 21) := by
  have h3 := three_not_dvd (by omega) hq
  have hf : fold (3 * (2 * k + 1)) (2 * 10) = 20 := fold_small (by omega)
  have fr : ∀ y, 1 ≤ y → y + 2 ≤ k → y % 3 ≠ 0 → y ≠ (2 * k + 1) % 3 →
      y ≠ (2 * k + 1) % 3 + 3 → y ≠ (2 * k + 1) % 3 + 6 → Free3 k b y :=
    fun y h1 h2 h3 h4 h5 h6 => free3_of_small (by omega) b h1 h2 h3 h4 h5 h6
  unfold Chk3 Chk15 Chk21
  rw [hf]
  refine ⟨⟨hb, fr 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fr 20 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    by omega, by omega, by omega⟩, ⟨hb, ?_, ?_, ?_, by omega, by omega, by omega, ?_, by omega,
    by omega, by omega⟩, ⟨hb, ?_, ?_, ?_, by omega, by omega, by omega⟩⟩ <;>
    exact fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! #### The bases `3q`, `15q`, `21q` -/

/-- The odd `k ∈ [5, 42]` with `2k + 1` prime. -/
theorem small_prime_cases {k : ℕ} (hk : 5 ≤ k) (hk43 : k < 43) (hq : (2 * k + 1).Prime) :
    k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 11 ∨ k = 14 ∨ k = 15 ∨ k = 18 ∨ k = 20 ∨ k = 21 ∨
      k = 23 ∨ k = 26 ∨ k = 29 ∨ k = 30 ∨ k = 33 ∨ k = 35 ∨ k = 36 ∨ k = 39 ∨ k = 41 := by
  have key : ∀ k < 43, (5 ≤ k ∧ (2 * k + 1) % 3 ≠ 0 ∧ (3 * (2 * k + 1)) % 5 ≠ 0 ∧
      (3 * (2 * k + 1)) % 7 ≠ 0) →
      k ∈ [5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 26, 29, 30, 33, 35, 36, 39, 41] := by
    decide
  simpa using key k hk43 ⟨hk, three_not_dvd hk hq,
    mod_ne_zero_of_prime hq Nat.prime_five (by omega) (by omega),
    mod_ne_zero_of_prime hq (by decide : Nat.Prime 7) (by omega) (by omega)⟩

theorem invSF_seed {n : ℕ} {Ls : List (List ℕ)} {u v : ℕ} (h : SeedInv n Ls u v) :
    Nonempty (InvSF n) := invSF_of_seedInv h

/-- **Base `D(3q)`, `q ≥ 13` prime.** The frozen decomposition of `T_{3q}` for `q ≥ 17`, the
seed `D(39)` for `q = 13`. -/
theorem invSF_three_mul {q : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q) : Nonempty (InvSF (3 * q)) := by
  obtain ⟨k, rfl⟩ := hq.odd_of_ne_two (by omega)
  by_cases hk : 43 ≤ k
  · obtain ⟨b, hb⟩ := exists_flip (k := k) (by omega) (three_not_dvd (by omega) hq)
    exact inv3_of_chk (by omega) hq (chk_large hk hq b hb).1
  rcases small_prime_cases (by omega) (by omega) hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact invSF_seed (Ls := seed39) (u := 2) (v := 8) (by decide +kernel)
  · exact inv3_of_chk (b := true) (u := 25) (v := 4) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 25) (v := 2) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 4) (v := 1) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 4) (v := 1) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 5) (v := 2) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 5) (v := 2) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 4) (v := 1) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := true) (u := 5) (v := 2) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 4) (v := 1) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := true) (u := 7) (v := 1) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 4) (v := 1) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := true) (u := 5) (v := 2) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 5) (v := 2) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := true) (u := 7) (v := 1) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 5) (v := 2) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := true) (u := 5) (v := 2) (by omega) hq (by decide +kernel)
  · exact inv3_of_chk (b := false) (u := 4) (v := 1) (by omega) hq (by decide +kernel)

/-- **Base `D(15q)`, `q ≥ 11` prime.** `INTRO(5)` on the frozen `D(3q)` for `q ≥ 17`, seeds
`D(165)`, `D(195)` for `q = 11, 13`. -/
theorem invSF_fifteen_mul {q : ℕ} (hq : q.Prime) (hq11 : 11 ≤ q) :
    Nonempty (InvSF (15 * q)) := by
  obtain ⟨k, rfl⟩ := hq.odd_of_ne_two (by omega)
  rw [show 15 * (2 * k + 1) = 5 * (3 * (2 * k + 1)) by ring]
  by_cases hk : 43 ≤ k
  · obtain ⟨b, hb⟩ := exists_flip (k := k) (by omega) (three_not_dvd (by omega) hq)
    exact inv15_of_chk (by omega) hq (by omega) (chk_large hk hq b hb).2.1
  rcases small_prime_cases (by omega) (by omega) hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact invSF_seed (Ls := seed165) (u := 76) (v := 8) (by decide +kernel)
  · exact invSF_seed (Ls := seed195) (u := 76) (v := 2) (by decide +kernel)
  · exact inv15_of_chk (b := true) (u := 25) (v := 4) (g := 10) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 25) (v := 28) (g := 2) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 4) (v := 1) (g := 7) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 4) (v := 38) (g := 1) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 5) (v := 2) (g := 7) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 5) (v := 14) (g := 2) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 4) (v := 7) (g := 1) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := true) (u := 5) (v := 11) (g := 2) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 4) (v := 14) (g := 1) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := true) (u := 7) (v := 1) (g := 4) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 4) (v := 13) (g := 1) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := true) (u := 5) (v := 2) (g := 8) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 5) (v := 14) (g := 2) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := true) (u := 7) (v := 17) (g := 1) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 5) (v := 11) (g := 2) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := true) (u := 5) (v := 8) (g := 2) (by omega) hq (by omega)
      (by decide +kernel)
  · exact inv15_of_chk (b := false) (u := 4) (v := 1) (g := 7) (by omega) hq (by omega)
      (by decide +kernel)

/-- `INTRO(7)` on the seed `D(69)` (anchor `5, 10`, M-row `2`). -/
theorem invSF_483 : Nonempty (InvSF (7 * 69)) := by
  have h : SeedOK 69 seed69 ∧ FreeL 69 seed69 5 ∧ FreeL 69 seed69 10 ∧ FreeL 69 seed69 2 := by
    decide +kernel
  obtain ⟨hok, h5, h10, h2⟩ := h
  have hf : fold 69 (2 * 5) = 10 := by decide
  exact intro_seven_preserve (by decide) (by omega) (by decide) (seedDecomp 69 seed69 hok)
    (seedDecomp_isFree hok h5.1 h5.2.1 h5.2.2)
    (hf ▸ seedDecomp_isFree hok h10.1 h10.2.1 h10.2.2) (seedDecomp_isFree hok h2.1 h2.2.1 h2.2.2)
    (by omega) (by rw [hf]; omega) (zmod_seven (by decide) (by decide))

/-- **Base `D(21q)`, `q ≥ 11` prime.** `INTRO(7)` on the frozen `D(3q)` for `q ≥ 17`,
`q ≠ 23`; `INTRO(7)` on the seed `D(69)` for `q = 23`; seeds `D(231)`, `D(273)` for
`q = 11, 13`. -/
theorem invSF_twentyone_mul {q : ℕ} (hq : q.Prime) (hq11 : 11 ≤ q) :
    Nonempty (InvSF (21 * q)) := by
  obtain ⟨k, rfl⟩ := hq.odd_of_ne_two (by omega)
  by_cases hk : 43 ≤ k
  · obtain ⟨b, hb⟩ := exists_flip (k := k) (by omega) (three_not_dvd (by omega) hq)
    rw [show 21 * (2 * k + 1) = 7 * (3 * (2 * k + 1)) by ring]
    exact inv21_of_chk (by omega) hq (by omega) (chk_large hk hq b hb).2.2
  rcases small_prime_cases (by omega) (by omega) hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact invSF_seed (Ls := seed231) (u := 10) (v := 1) (by decide +kernel)
  · exact invSF_seed (Ls := seed273) (u := 2) (v := 8) (by decide +kernel)
  · rw [show 21 * (2 * 8 + 1) = 7 * (3 * (2 * 8 + 1)) by rfl]
    exact inv21_of_chk (b := true) (u := 25) (v := 10) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 9 + 1) = 7 * (3 * (2 * 9 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 25) (v := 5) (by omega) hq (by omega) (by decide +kernel)
  · exact invSF_483
  · rw [show 21 * (2 * 14 + 1) = 7 * (3 * (2 * 14 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 4) (v := 1) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 15 + 1) = 7 * (3 * (2 * 15 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 5) (v := 17) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 18 + 1) = 7 * (3 * (2 * 18 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 5) (v := 2) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 20 + 1) = 7 * (3 * (2 * 20 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 4) (v := 13) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 21 + 1) = 7 * (3 * (2 * 21 + 1)) by rfl]
    exact inv21_of_chk (b := true) (u := 5) (v := 8) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 23 + 1) = 7 * (3 * (2 * 23 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 4) (v := 19) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 26 + 1) = 7 * (3 * (2 * 26 + 1)) by rfl]
    exact inv21_of_chk (b := true) (u := 7) (v := 4) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 29 + 1) = 7 * (3 * (2 * 29 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 4) (v := 10) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 30 + 1) = 7 * (3 * (2 * 30 + 1)) by rfl]
    exact inv21_of_chk (b := true) (u := 5) (v := 19) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 33 + 1) = 7 * (3 * (2 * 33 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 5) (v := 11) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 35 + 1) = 7 * (3 * (2 * 35 + 1)) by rfl]
    exact inv21_of_chk (b := true) (u := 7) (v := 1) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 36 + 1) = 7 * (3 * (2 * 36 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 5) (v := 17) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 39 + 1) = 7 * (3 * (2 * 39 + 1)) by rfl]
    exact inv21_of_chk (b := true) (u := 5) (v := 2) (by omega) hq (by omega) (by decide +kernel)
  · rw [show 21 * (2 * 41 + 1) = 7 * (3 * (2 * 41 + 1)) by rfl]
    exact inv21_of_chk (b := false) (u := 4) (v := 13) (by omega) hq (by omega) (by decide +kernel)

/-- **Seed base `D(35)`.** -/
theorem invSF_35 : Nonempty (InvSF 35) :=
  invSF_seed (Ls := seed35) (u := 9) (v := 1) (by decide +kernel)

/-- **Seed base `D(105)`.** -/
theorem invSF_105 : Nonempty (InvSF 105) :=
  invSF_seed (Ls := seed105) (u := 1) (v := 4) (by decide +kernel)

end AutoMath.OpenDiscovery.SquareFree
