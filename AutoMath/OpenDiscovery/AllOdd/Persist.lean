import AutoMath.OpenDiscovery.AllOdd.GSelect
import AutoMath.OpenDiscovery.SquareFree.Invariant

/-!
# Lemma P (persistence of the invariant through `INTRO(P)`)

The induction on `ω(n)` carries an invariant `InvP m`: a decomposition `D(m)`, a free anchor
pair `u, u₂ = SquareFree.fold m (2u)` (`u₂ ≠ u`), and spares `v`, `g?` that are free, distinct
from the anchor and **spare-safe**. This file proves that `INTRO(P)` (Theorem 3 from a selection,
`exists_introP_of_spec`) preserves it.

## Main results

* `SpareSafeP` — spare-safety for all prime powers `P' = q ^ a ≥ 11` with `q ∤ m`;
  `spareSafeP_of_sub` (two spares differing by `δ m`, `1 ≤ δ ≤ 10`), `spareSafe_of_spareSafeP`.
* `InvP`, `InvP.PowSafe`, `HasClassSpare`, `invP_of_invSF` (**B5**).
* `anchorLift`, `persist_anchor` (**B2**): the reserved anchor `u' = u + c_A m` (`c_A ∈ {0, 1}`,
  `p ∤ u'`) and `u₂' = SquareFree.fold (P m) (2 u')` are lifts of `u` and `u₂`, prime to `P m`,
  distinct;
  `five_N_lt` (`(5N + 5) / 2 < P` for `P ∉ {3, 5, 9}`), `exists_anchor_lift` (a generic anchor
  among the lifts of a row, via the doubling-fold bijection).
* `exists_consec_free` (**B3**, pigeonhole): if fewer than `K` lifts of a row are excluded, two
  consecutive same-orientation lifts `z, z + m` avoid them; `exists_two_free_fwd` (`K ≤ 10`).
* `persist_class_spares` (**B4**): for `3 q' ≤ K + 1` a free row in a prescribed class modulo
  `q'` among the lifts of an unused unit row.
* `introP_preserve`, `introP_preserve_small` — `InvP m` + a selection (`SelSpec`, the H3
  certificate) + an M-block (H2) give `InvP (P m)` with `PowSafe`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### Spare-safety for prime powers -/

/-- For every prime power `q ^ a ≥ 11` with `q ∤ m`, one of the spares `v`, `g` is not divisible
by `q ^ a`. -/
def SpareSafeP (m v : ℕ) (g? : Option ℕ) : Prop :=
  ∀ q a : ℕ, q.Prime → 1 ≤ a → 11 ≤ q ^ a → ¬ q ∣ m →
    ¬ q ^ a ∣ v ∨ ∃ g, g? = some g ∧ ¬ q ^ a ∣ g

/-- Spare-safety for prime powers implies spare-safety for primes. -/
theorem spareSafe_of_spareSafeP {m v : ℕ} {g? : Option ℕ} (h : SpareSafeP m v g?) :
    SpareSafe m v g? := fun q hq hq11 hqm => by
  have := h q 1 hq le_rfl (by rw [pow_one]; exact hq11) hqm
  simpa only [pow_one] using this

/-- Two spares differing by `δ m₀` (`1 ≤ δ ≤ 10`, `m₀ ∣ m`) are safe for all prime powers. -/
theorem spareSafeP_of_sub {m m₀ v g δ : ℕ} (hδ1 : 1 ≤ δ) (hδ : δ ≤ 10) (hm₀ : m₀ ∣ m)
    (h : g = v + δ * m₀) : SpareSafeP m v (some g) := by
  intro q a hq ha hq11 hqm
  by_cases hv : q ^ a ∣ v
  · refine Or.inr ⟨g, rfl, fun hg => ?_⟩
    have hd : q ^ a ∣ δ * m₀ := by
      have := Nat.dvd_sub hg hv
      rwa [h, Nat.add_sub_cancel_left] at this
    have hcop : Nat.Coprime (q ^ a) m₀ :=
      Nat.Coprime.pow_left a ((Nat.coprime_comm.mp (coprime_of_prime hq hqm)).coprime_dvd_right
        hm₀)
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hd)
    omega
  · exact Or.inl hv

/-- A spare `v ∈ [1, 10]` is safe on its own. -/
theorem spareSafeP_of_lt_eleven {m v : ℕ} (g? : Option ℕ) (hv : 1 ≤ v ∧ v < 11) :
    SpareSafeP m v g? := fun q a _ _ hq11 _ => Or.inl fun h => by
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Spare-safety for primes gives spare-safety for the prime powers `q ^ a` with `q ≥ 11`. -/
theorem spareSafeP_of_spareSafe_large {m v : ℕ} {g? : Option ℕ} (h : SpareSafe m v g?)
    {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hq11 : 11 ≤ q) (hqm : ¬ q ∣ m) :
    ¬ q ^ a ∣ v ∨ ∃ g, g? = some g ∧ ¬ q ^ a ∣ g := by
  have hqa : q ∣ q ^ a := dvd_pow_self q (by omega)
  rcases h q hq hq11 hqm with h1 | ⟨g, hg, h2⟩
  · exact Or.inl fun h' => h1 (hqa.trans h')
  · exact Or.inr ⟨g, hg, fun h' => h2 (hqa.trans h')⟩

/-! ### The invariant -/

/-- The admissible classes of `TABLE` for `P' ∈ {5, 7, 9}`: `w = v m⁻¹ (mod P')` lies in
`{4}`, `{1, 2, 5}`, `{4, 7, 8}`. -/
def ClassOK (P' m v : ℕ) : Prop :=
  (P' = 5 ∧ (v : ZMod 5) * (m : ZMod 5)⁻¹ = 4) ∨
    (P' = 7 ∧ ((v : ZMod 7) * (m : ZMod 7)⁻¹ = 1 ∨ (v : ZMod 7) * (m : ZMod 7)⁻¹ = 2 ∨
      (v : ZMod 7) * (m : ZMod 7)⁻¹ = 5)) ∨
    (P' = 9 ∧ ((v : ZMod 9) * (m : ZMod 9)⁻¹ = 4 ∨ (v : ZMod 9) * (m : ZMod 9)⁻¹ = 7 ∨
      (v : ZMod 9) * (m : ZMod 9)⁻¹ = 8))

/-- **Class spare** for `INTRO(P')`, `P' ∈ {5, 7, 9}`: a free row outside the anchor pair whose
class `v m⁻¹ (mod P')` is in `TABLE[P']`. -/
def HasClassSpare {m : ℕ} (D : Decomp m) (u P' : ℕ) : Prop :=
  ∃ v, D.IsFree v ∧ v ≠ u ∧ v ≠ SquareFree.fold m (2 * u) ∧ ClassOK P' m v

/-- **`Inv_P(m)`**: a decomposition of `T_m` with a free anchor pair
`u ≠ u₂ = SquareFree.fold m (2u)` and
free spares `v`, `g?`, distinct from the anchor pair and from each other, spare-safe for every
prime `≥ 11` prime to `m`. -/
structure InvP (m : ℕ) where
  /-- the decomposition `D(m)` -/
  decomp : Decomp m
  /-- the anchor row -/
  u : ℕ
  /-- the first spare -/
  v : ℕ
  /-- the optional second spare -/
  g? : Option ℕ
  hu : decomp.IsFree u
  hu' : decomp.IsFree (SquareFree.fold m (2 * u))
  huu' : SquareFree.fold m (2 * u) ≠ u
  hv : decomp.IsFree v
  hvu : v ≠ u
  hvu' : v ≠ SquareFree.fold m (2 * u)
  hg : ∀ g, g? = some g → decomp.IsFree g ∧ g ≠ u ∧ g ≠ SquareFree.fold m (2 * u) ∧ g ≠ v
  hsafe : SpareSafe m v g?

namespace InvP

variable {m : ℕ}

/-- Spare-safety of the spares of `I` for all prime powers `≥ 11` (hypothesis **H2** for every
later `INTRO(P')`, `P' ≥ 11`). -/
def PowSafe (I : InvP m) : Prop := SpareSafeP m I.v I.g?

/-- The number of blocks of the decomposition is not needed; **H3 readiness** is the existence
of a free row outside `{u, u₂, v}` (a unit row of the next `INTRO`). -/
def HasUnitRow (I : InvP m) : Prop :=
  ∃ y, I.decomp.IsFree y ∧ y ≠ I.u ∧ y ≠ SquareFree.fold m (2 * I.u) ∧ y ≠ I.v

end InvP

/-- A free row is prime to `m`: every non-unit row is covered by `D`. -/
theorem coprime_of_isFree {m : ℕ} {D : Decomp m} {y : ℕ} (h : D.IsFree y) : Nat.Coprime y m := by
  by_contra hc
  obtain ⟨i, r, hr⟩ := D.cov y (mem_Icc.mpr ⟨h.1, h.2.1⟩) hc
  exact h.2.2 (Decomp.mem_used.mpr ⟨i, r, hr⟩)

/-- **B5.** Every `Inv_SF(m)` is an `Inv_P(m)` (with the same decomposition, anchor and spares).
The anchor pair is distinct by `anchor` (`T3General.lean`). -/
def invP_of_invSF {m : ℕ} (I : InvSF m) (hm5 : 5 ≤ m) (hm : Odd m) : InvP m where
  decomp := I.decomp
  u := I.u
  v := I.v
  g? := I.g?
  hu := I.hu
  hu' := I.hu'
  huu' := by
    obtain ⟨k, hk⟩ := hm
    have hk2 : 2 ≤ k := by omega
    subst hk
    have h1 := I.hu.1
    have h2 : I.u ≤ k := by have := I.hu.2.1; omega
    exact (anchor hk2 h1 h2 (coprime_of_isFree I.hu)).1.symm
  hv := I.hv
  hvu := I.hvu
  hvu' := I.hvu'
  hg := I.hg
  hsafe := I.hsafe

theorem invP_of_invSF_u {m : ℕ} (I : InvSF m) (hm5 : 5 ≤ m) (hm : Odd m) :
    (invP_of_invSF I hm5 hm).u = I.u := rfl

/-- Prime-power spare-safety of an `Inv_SF` base whose spares are small or differ by `δ m₀`
(the two shapes produced by `SquareFree/Bases.lean` and `SquareFree/Invariant.lean`). -/
theorem powSafe_of_invSF {m : ℕ} (I : InvSF m) (hm5 : 5 ≤ m) (hm : Odd m)
    (h : (1 ≤ I.v ∧ I.v < 11) ∨ ∃ g δ m₀, I.g? = some g ∧ 1 ≤ δ ∧ δ ≤ 10 ∧ m₀ ∣ m ∧
      g = I.v + δ * m₀) :
    (invP_of_invSF I hm5 hm).PowSafe := by
  rcases h with h | ⟨g, δ, m₀, hg, hδ1, hδ, hm₀, he⟩
  · exact spareSafeP_of_lt_eleven _ h
  · change SpareSafeP m I.v I.g?
    rw [hg]
    exact spareSafeP_of_sub hδ1 hδ hm₀ he

/-! ### B2: the anchor -/

section Anchor

variable {m p : ℕ}

/-- The reserved anchor lift `u' = u + c_A m`, `c_A ∈ {0, 1}` least with `p ∤ u'`. -/
def anchorLift (m p u : ℕ) : ℕ := if p ∣ u then u + m else u

theorem not_dvd_anchorLift (hpm : ¬ p ∣ m) (u : ℕ) : ¬ p ∣ anchorLift m p u := by
  unfold anchorLift
  split_ifs with h
  · exact fun h' => hpm ((Nat.dvd_add_right h).mp h')
  · exact h

theorem anchorLift_eq (u : ℕ) :
    ∃ c ≤ 1, anchorLift m p u = fwdLift m u c := by
  unfold anchorLift fwdLift
  split_ifs
  · exact ⟨1, le_rfl, by ring⟩
  · exact ⟨0, Nat.zero_le _, by ring⟩

/-- **B2 (anchor).** For `K ≥ 1` and `m ≥ 5`, the reserved anchor `u'` is a lift of `u`,
`u₂' = fold (P m) (2 u')` is a lift of `u₂ = fold m (2u)`, both are prime to `p` and to `P m`,
and `u₂' ≠ u'`. -/
theorem persist_anchor (hm : Odd m) (hm5 : 5 ≤ m) (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m)
    {e : ℕ} (he : 1 ≤ e) (hK : 1 ≤ (p ^ e - 1) / 2) {u : ℕ} (hu1 : 1 ≤ u)
    (huk : u ≤ (m - 1) / 2) (hucop : Nat.Coprime u m) :
    anchorLift m p u ∈ lifts m (p ^ e) u ∧
      SquareFree.fold (p ^ e * m) (2 * anchorLift m p u) ∈
        lifts m (p ^ e) (SquareFree.fold m (2 * u)) ∧
      ¬ p ∣ anchorLift m p u ∧ ¬ p ∣ SquareFree.fold (p ^ e * m) (2 * anchorLift m p u) ∧
      Nat.Coprime (anchorLift m p u) (p ^ e * m) ∧
      Nat.Coprime (SquareFree.fold (p ^ e * m) (2 * anchorLift m p u)) (p ^ e * m) ∧
      SquareFree.fold (p ^ e * m) (2 * anchorLift m p u) ≠ anchorLift m p u := by
  have hPo : Odd (p ^ e) := (odd_of_prime hp hp2).pow
  have hm' := Nat.odd_iff.mp hm
  obtain ⟨c, hc1, hc⟩ := anchorLift_eq (m := m) (p := p) u
  have hmem : anchorLift m p u ∈ lifts m (p ^ e) u :=
    hc ▸ mem_lifts.mpr (Or.inl ⟨c, hc1.trans hK, rfl⟩)
  have hu2' := mapsTo_fold_two_mul_liftsP hPo hm hu1 huk (odd_of_prime hp hp2)
    (Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m) hmem
  have hnp := not_dvd_anchorLift hpm u
  have hnp2 : ¬ p ∣ SquareFree.fold (p ^ e * m) (2 * anchorLift m p u) :=
    fun h => hnp (hu2'.2.mp h)
  have hmk : 2 * ((m - 1) / 2) + 1 = m := by omega
  obtain ⟨hne, h21, h2k, hcop2, -⟩ := anchor (k := (m - 1) / 2) (u := u) (by omega) hu1 huk
    (by rwa [hmk])
  rw [hmk] at hne h21 h2k hcop2
  have hcopP : ∀ {z : ℕ} {y : ℕ}, y ≤ (m - 1) / 2 → Nat.Coprime y m →
      z ∈ lifts m (p ^ e) y → ¬ p ∣ z → Nat.Coprime z (p ^ e * m) := fun hyk hy hz hpz =>
    (coprime_mul_of_mem_liftsP hp hm hyk hy hz he).mpr hpz
  refine ⟨hmem, hu2'.1, hnp, hnp2, hcopP huk hucop hmem hnp,
    hcopP h2k hcop2 hu2'.1 hnp2, ?_⟩
  exact ne_of_mem_lifts hm h21 h2k hu1 huk (Ne.symm hne) hu2'.1 hmem

/-- `(5 N + 5) / 2 < P` for every odd prime power `P = p ^ a ∉ {3, 5, 9}`. -/
theorem five_N_lt {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (h3 : p ^ a ≠ 3)
    (h5 : p ^ a ≠ 5) (h9 : p ^ a ≠ 9) : (5 * p ^ (a - 1) + 5) / 2 < p ^ a := by
  have hP : p ^ a = p * p ^ (a - 1) := pow_eq_mul_pow_pred ha
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hN : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
  rcases (show p = 3 ∨ p = 5 ∨ 7 ≤ p by
    rcases (show p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ 7 ≤ p by omega) with h | h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hp) (by decide)
    · exact Or.inr (Or.inl h)
    · exact absurd (h ▸ hp) (by decide)
    · exact Or.inr (Or.inr h)) with h | h | h
  · subst h
    -- `N = 3 ^ (a - 1) ≥ 9`, since `P ∉ {3, 9}`
    have hN9 : 9 ≤ 3 ^ (a - 1) := by
      rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with h | h | h
      · subst h; exact absurd rfl h3
      · subst h; exact absurd rfl h9
      · calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · subst h
    have hN5 : 5 ≤ 5 ^ (a - 1) := by
      rcases (show a = 1 ∨ 2 ≤ a by omega) with h | h
      · subst h; exact absurd rfl h5
      · calc 5 = 5 ^ 1 := by norm_num
          _ ≤ 5 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have := Nat.mul_le_mul_right (p ^ (a - 1)) h
    omega

/-- **Generic anchor among the lifts of a row.** If the excluded lifts `B₁` of `y` and the
excluded lifts `B₂` of `SquareFree.fold m (2y)` together with the `N` `p`-divisible lifts number
fewer than
`P`, some lift `x` of `y` prime to `p` has `x ∉ B₁` and `SquareFree.fold (P m) (2x) ∉ B₂`. -/
theorem exists_anchor_lift (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) {e : ℕ}
    (he : 1 ≤ e) {y : ℕ} (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) (B₁ B₂ : Finset ℕ)
    (hB : B₁.card + B₂.card + p ^ (e - 1) < p ^ e) :
    ∃ x ∈ lifts m (p ^ e) y, ¬ p ∣ x ∧ x ∉ B₁ ∧ SquareFree.fold (p ^ e * m) (2 * x) ∉ B₂ := by
  classical
  have hPo : Odd (p ^ e) := (odd_of_prime hp hp2).pow
  set f : ℕ → ℕ := fun x => SquareFree.fold (p ^ e * m) (2 * x) with hf
  set L := lifts m (p ^ e) y with hL
  have hinj : Set.InjOn f (L : Set ℕ) := injOn_fold_two_mul_lifts hPo hm hy1 hyk
  by_contra hno
  have hsub : L ⊆ (L.filter (p ∣ ·) ∪ B₁) ∪ L.filter (fun x => f x ∈ B₂) := by
    intro x hx
    by_cases h1 : p ∣ x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h1⟩))
    by_cases h2 : x ∈ B₁
    · exact mem_union_left _ (mem_union_right _ h2)
    by_cases h3 : f x ∈ B₂
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h3⟩)
    exact absurd ⟨x, hx, h1, h2, h3⟩ hno
  have hc3 : (L.filter (fun x => f x ∈ B₂)).card ≤ B₂.card :=
    card_le_card_of_injOn f (fun x hx => (mem_filter.mp hx).2)
      (hinj.mono fun x hx => (mem_filter.mp hx).1)
  have hcL : L.card = p ^ e := card_liftsP hm hPo hy1 hyk
  have hcD : (L.filter (p ∣ ·)).card = p ^ (e - 1) :=
    card_filter_dvd_lifts_pow hp hp2 he hpm hm hy1 hyk
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

end Anchor

/-! ### B3: two consecutive free lifts (pigeonhole) -/

section Spares

variable {m : ℕ}

theorem liftO_succ (hm : Odd m) {y : ℕ} (hyk : y ≤ (m - 1) / 2) {o : Bool} {c : ℕ}
    (hc : o = false → 1 ≤ c) : liftO m y o (c + 1) = liftO m y o c + m := by
  have hm' := Nat.odd_iff.mp hm
  cases o
  · have h1 := hc rfl
    have : m ≤ c * m := Nat.le_mul_of_pos_left m (by omega)
    simp only [liftO_false, bwdLift, add_mul, one_mul]
    omega
  · simp only [liftO_true, fwdLift, add_mul, one_mul]
    omega

/-- **Pigeonhole (B3).** If fewer than `K = (P - 1) / 2` values are excluded, the row `y` has two
lifts `liftO y o c` and `liftO y o (c + 1)` of the same orientation avoiding them. The `K` pairs
`(2j, 2j + 1)` forward and `(2j + 1, 2j + 2)` backward are pairwise disjoint. -/
theorem exists_consec_free (hm : Odd m) {y : ℕ} (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {P : ℕ}
    (Bad : Finset ℕ) (hB : Bad.card < (P - 1) / 2) :
    ∃ o c, ValidC P o c ∧ ValidC P o (c + 1) ∧ liftO m y o c ∉ Bad ∧
      liftO m y o (c + 1) ∉ Bad := by
  classical
  by_contra hno
  set K := (P - 1) / 2 with hK
  let o : ℕ → Bool := fun t => decide (t % 2 = 0)
  let j : ℕ → ℕ := fun t => if liftO m y (o t) t ∈ Bad then 0 else 1
  let f : ℕ → ℕ := fun t => liftO m y (o t) (t + j t)
  have hv : ∀ t < K, ∀ i ≤ 1, ValidC P (o t) (t + i) := by
    intro t ht i hi
    refine ⟨by omega, fun h => ?_⟩
    have : ¬ t % 2 = 0 := by simpa [o] using h
    omega
  have hmaps : Set.MapsTo f (range K : Set ℕ) (Bad : Set ℕ) := by
    intro t ht
    have ht' : t < K := mem_range.mp (mem_coe.mp ht)
    simp only [f, j, mem_coe]
    split_ifs with h
    · simpa using h
    · by_contra h'
      exact hno ⟨o t, t, hv t ht' 0 (by omega), hv t ht' 1 le_rfl, h, h'⟩
  have hinj : Set.InjOn f (range K : Set ℕ) := by
    intro t ht t' ht' h
    have hvt := hv t (mem_range.mp (mem_coe.mp ht)) (j t) (by simp only [j]; split_ifs <;> omega)
    have hvt' := hv t' (mem_range.mp (mem_coe.mp ht')) (j t')
      (by simp only [j]; split_ifs <;> omega)
    obtain ⟨-, ho, hc⟩ := liftO_inj hm hy1 hyk hy1 hyk hvt.2 hvt'.2 h
    have hj : j t ≤ 1 := by simp only [j]; split_ifs <;> omega
    have hj' : j t' ≤ 1 := by simp only [j]; split_ifs <;> omega
    have ho' : (t % 2 = 0 ↔ t' % 2 = 0) := by simpa [o] using ho
    omega
  have := card_le_card_of_injOn f hmaps hinj
  rw [card_range] at this
  omega

/-- Two distinct free forward lifts of `y` when at most `g` forward lifts are excluded and
`g + 1 ≤ K`; their parameters differ by at most `K`. -/
theorem exists_two_free_fwd {y P g : ℕ} (Bad : Finset ℕ)
    (hB : (Bad.filter (· ∈ fwdLifts m P y)).card ≤ g) (hg : g + 1 ≤ (P - 1) / 2) (hm0 : 0 < m) :
    ∃ c c', c < c' ∧ c' ≤ (P - 1) / 2 ∧ fwdLift m y c ∉ Bad ∧ fwdLift m y c' ∉ Bad := by
  classical
  set K := (P - 1) / 2 with hK
  set F := (range (K + 1)).filter (fun c => fwdLift m y c ∉ Bad) with hF
  set G := (range (K + 1)).filter (fun c => fwdLift m y c ∈ Bad) with hG
  have h1 : G.card + F.card = K + 1 := by
    rw [hG, hF, card_filter_add_card_filter_not, card_range]
  have hinj : Set.InjOn (fwdLift m y) (G : Set ℕ) := fun c _ c' _ h => by
    unfold fwdLift at h
    exact Nat.eq_of_mul_eq_mul_right hm0 (by omega)
  have h2 : G.card ≤ g := by
    refine (card_le_card_of_injOn (fwdLift m y) (t := Bad.filter (· ∈ fwdLifts m P y))
      (fun c hc => ?_) hinj).trans hB
    obtain ⟨hc1, hc2⟩ := mem_filter.mp (mem_coe.mp hc)
    exact mem_coe.mpr (mem_filter.mpr ⟨hc2, mem_image.mpr ⟨c, hc1, rfl⟩⟩)
  have hF2 : 1 < F.card := by omega
  obtain ⟨c, hc, c', hc', hne⟩ := one_lt_card.mp hF2
  obtain ⟨hcr, hcB⟩ := mem_filter.mp hc
  obtain ⟨hcr', hcB'⟩ := mem_filter.mp hc'
  have := mem_range.mp hcr
  have := mem_range.mp hcr'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨c, c', h, by omega, hcB, hcB'⟩
  · exact ⟨c', c, h, by omega, hcB', hcB⟩

end Spares

/-! ### B4: class spares -/

section ClassSpares

variable {m p : ℕ}

/-- **B4 (class spares).** Let `q ≥ 3` be prime to `n = P m` and let `y` be a row of which at most
one lift prime to `p` is used. If `3 q ≤ K + 1`, then for every class `w` some free forward lift
`z` of `y` has `z ≡ w n (mod q)`: the parameters `c ≡ (w n - y) m⁻¹ (mod q)` in `[0, 3q - 1]`
give three lifts, at most one of them divisible by `p`. -/
theorem exists_class_lift (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) {e : ℕ} (he : 1 ≤ e)
    {q : ℕ}
    (hq : 3 ≤ q) (hqn : Nat.Coprime q (p ^ e * m)) (hK : 3 * q ≤ (p ^ e - 1) / 2 + 1)
    {y : ℕ} (Used : ℕ → Prop)
    (hone : ∀ s : Finset ℕ, (∀ z ∈ s, Used z ∧ ¬ p ∣ z) → s ⊆ lifts m (p ^ e) y → s.card ≤ 1)
    (w : ZMod q) :
    ∃ z ∈ lifts m (p ^ e) y, ¬ Used z ∧ (z : ZMod q) = w * ((p ^ e * m : ℕ) : ZMod q) := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hqm : Nat.Coprime q m := Nat.Coprime.coprime_dvd_right (dvd_mul_left m _) hqn
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.coprime_zero_right] at hqm
      omega
    · exact h
  have hqp : ¬ p ∣ q := fun h => by
    have h2 : p ∣ Nat.gcd q (p ^ e * m) :=
      Nat.dvd_gcd h ((dvd_pow_self p (by omega)).mul_right m)
    rw [hqn] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  set n := p ^ e * m with hn
  set r := (((w * (n : ZMod q) - (y : ZMod q)) * (m : ZMod q)⁻¹)).val with hr
  have hrq : r < q := ZMod.val_lt _
  have hmm : (m : ZMod q)⁻¹ * (m : ZMod q) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one m hqm.symm
  have hcast : ∀ i : ℕ, ((fwdLift m y (r + i * q) : ℕ) : ZMod q) = w * (n : ZMod q) := by
    intro i
    simp only [fwdLift, Nat.cast_add, Nat.cast_mul, hr, ZMod.natCast_zmod_val, ZMod.natCast_self,
      mul_zero, add_zero]
    calc (y : ZMod q) + (w * (n : ZMod q) - y) * (m : ZMod q)⁻¹ * m
        = y + (w * (n : ZMod q) - y) * ((m : ZMod q)⁻¹ * m) := by ring
      _ = w * n := by rw [hmm]; ring
  have hmem : ∀ i ≤ 2, fwdLift m y (r + i * q) ∈ lifts m (p ^ e) y := fun i hi =>
    mem_lifts.mpr (Or.inl ⟨_, by have := Nat.mul_le_mul_right q hi; omega, rfl⟩)
  have hstep : ∀ i, fwdLift m y (r + (i + 1) * q) = fwdLift m y (r + i * q) + q * m := by
    intro i
    simp only [fwdLift]
    ring
  have hqm0 : 0 < q * m := Nat.mul_pos (by omega) hm0
  have hnd : ¬ p ∣ q * m := fun h => ((Nat.Prime.dvd_mul hp).mp h).elim hqp hpm
  have hnd2 : ¬ p ∣ 2 * (q * m) := fun h => ((Nat.Prime.dvd_mul hp).mp h).elim
    (fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)) hnd
  set z₀ := fwdLift m y (r + 0 * q) with hz₀
  set z₁ := fwdLift m y (r + 1 * q) with hz₁
  set z₂ := fwdLift m y (r + 2 * q) with hz₂
  have e₁ : z₁ = z₀ + q * m := hstep 0
  have e₂ : z₂ = z₁ + q * m := hstep 1
  by_contra hno
  have hU : ∀ i ≤ 2, Used (fwdLift m y (r + i * q)) := fun i hi => by
    by_contra h
    exact hno ⟨_, hmem i hi, h, hcast i⟩
  have hdiff : ∀ a b, b = a + q * m → ¬ (p ∣ a ∧ p ∣ b) := fun a b hab h => by
    have := Nat.dvd_sub h.2 h.1
    rw [hab, Nat.add_sub_cancel_left] at this
    exact hnd this
  have hdiff2 : ¬ (p ∣ z₀ ∧ p ∣ z₂) := fun h => by
    have := Nat.dvd_sub h.2 h.1
    rw [e₂, e₁, show z₀ + q * m + q * m - z₀ = 2 * (q * m) by omega] at this
    exact hnd2 this
  have htwo : ∀ a b, a ∈ lifts m (p ^ e) y → b ∈ lifts m (p ^ e) y → a ≠ b → Used a → Used b →
      ¬ p ∣ a → ¬ p ∣ b → False := fun a b ha hb hab hUa hUb hpa hpb => by
    have := hone {a, b} (by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨hUa, hpa⟩
      · rw [mem_singleton.mp hz]; exact ⟨hUb, hpb⟩) (by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ha
      · rw [mem_singleton.mp hz]; exact hb)
    rw [card_pair hab] at this
    omega
  have h0 := hmem 0 (by omega)
  have h1 := hmem 1 (by omega)
  have h2 := hmem 2 (by omega)
  have u0 := hU 0 (by omega)
  have u1 := hU 1 (by omega)
  have u2 := hU 2 (by omega)
  by_cases p0 : p ∣ z₀
  · have p1 : ¬ p ∣ z₁ := fun h => hdiff _ _ e₁ ⟨p0, h⟩
    have p2 : ¬ p ∣ z₂ := fun h => hdiff2 ⟨p0, h⟩
    exact htwo z₁ z₂ h1 h2 (by omega) u1 u2 p1 p2
  · by_cases p1 : p ∣ z₁
    · have p2 : ¬ p ∣ z₂ := fun h => hdiff _ _ e₂ ⟨p1, h⟩
      exact htwo z₀ z₂ h0 h2 (by omega) u0 u2 p0 p2
    · exact htwo z₀ z₁ h0 h1 (by omega) u0 u1 p0 p1

/-- From `z ≡ w n (mod q)` to the `TABLE` condition `z n⁻¹ ≡ w`. -/
theorem classOK_of_cast {n z : ℕ} {q : ℕ} [NeZero q] (hqn : Nat.Coprime n q) {w : ZMod q}
    (hz : (z : ZMod q) = w * (n : ZMod q)) : (z : ZMod q) * (n : ZMod q)⁻¹ = w := by
  rw [hz, mul_assoc, ZMod.coe_mul_inv_eq_one n hqn, mul_one]

end ClassSpares

/-! ### Assembling `Inv_P(P m)` -/

section Preserve

/-- Assembling an invariant from an anchor pair `u', u₂' = fold n (2u')` and two spares. -/
def mkInvP {n : ℕ} (D : Decomp n) (u' z₁ z₂ : ℕ) (hu : D.IsFree u')
    (hu' : D.IsFree (SquareFree.fold n (2 * u'))) (hne : SquareFree.fold n (2 * u') ≠ u')
    (hz₁ : D.IsFree z₁) (hz₂ : D.IsFree z₂) (h₁ : z₁ ≠ u') (h₁' : z₁ ≠ SquareFree.fold n (2 * u'))
    (h₂ : z₂ ≠ u') (h₂' : z₂ ≠ SquareFree.fold n (2 * u')) (h₂₁ : z₂ ≠ z₁)
    (hsafe : SpareSafeP n z₁ (some z₂)) : InvP n where
  decomp := D
  u := u'
  v := z₁
  g? := some z₂
  hu := hu
  hu' := hu'
  huu' := hne
  hv := hz₁
  hvu := h₁
  hvu' := h₁'
  hg g hg := by
    cases hg
    exact ⟨hz₂, h₂, h₂', h₂₁⟩
  hsafe := spareSafe_of_spareSafeP hsafe

variable {k p e : ℕ}

/-- The common part of Lemma P: the output of `exists_introP_of_spec` on an `Inv_P` base, with
its anchor facts. -/
theorem preserve_core (I : InvP (2 * k + 1)) {R Sf Sb : Finset ℕ} {S : SelData}
    (H : SelSpec k p e (PDecomp.ofDecomp I.decomp) R Sf Sb S) (hSu : S.u = I.u)
    (hR1 : anchorLift (2 * k + 1) p I.u ∈ R)
    (hR2 : SquareFree.fold (p ^ e * (2 * k + 1)) (2 * anchorLift (2 * k + 1) p I.u) ∈ R)
    {BM : Block (p ^ e * (2 * k + 1))} (hBM : IsMBlock (2 * k + 1) (p ^ e) S.v BM Sf Sb) :
    ∃ D : Decomp (p ^ e * (2 * k + 1)),
      (∀ y z, 1 ≤ y → y ≤ k → z ∈ lifts (2 * k + 1) (p ^ e) y → (D.IsFree z ↔ ¬ D.Uses z)) ∧
      D.IsFree (anchorLift (2 * k + 1) p I.u) ∧
      D.IsFree (SquareFree.fold (p ^ e * (2 * k + 1)) (2 * anchorLift (2 * k + 1) p I.u)) ∧
      (∀ s : Finset ℕ, (∀ z ∈ s, D.Uses z) → s ⊆ lifts (2 * k + 1) (p ^ e) I.u →
        s.card ≤ 2 * S.g) ∧
      (∀ y, S.IsUnit k y → ¬ I.decomp.Uses y →
        ∀ s : Finset ℕ, (∀ z ∈ s, D.Uses z) → s ⊆ fwdLifts (2 * k + 1) (p ^ e) y →
          s.card ≤ S.g) := by
  classical
  obtain ⟨D', hfree, hub, -, hunit⟩ := exists_introP_of_spec H hBM
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hPo : Odd (p ^ e) := (odd_of_prime H.hp H.hp2).pow
  have hk2 := H.hk
  have hK : 1 ≤ (p ^ e - 1) / 2 := by
    have : 3 ≤ p ^ e := by
      have h3 : 3 ≤ p := by have := H.hp.two_le; have := H.hp2; omega
      exact h3.trans (Nat.le_self_pow (by have := H.he; omega) p)
    omega
  have hu1 := I.hu.1
  have huk : I.u ≤ k := by have := I.hu.2.1; omega
  have hucop := coprime_of_isFree I.hu
  obtain ⟨hA1, hA2, -, -, -, -, -⟩ := persist_anchor (m := 2 * k + 1) hm (by omega) H.hp H.hp2
    H.hpm H.he hK hu1 (by omega) hucop
  let D := D'.toDecomp (fun _ h => h.1)
  have hfr : ∀ y z, 1 ≤ y → y ≤ k → z ∈ lifts (2 * k + 1) (p ^ e) y →
      (D.IsFree z ↔ ¬ D.Uses z) := by
    intro y z hy1 hyk hz
    obtain ⟨h1, h2⟩ := mem_Icc_of_mem_lifts hm hPo hy1 (by omega) hz
    exact ⟨fun h hu => h.2.2 (Decomp.mem_used.mpr hu),
      fun h => ⟨h1, h2, fun hu => h (Decomp.mem_used.mp hu)⟩⟩
  have hu2S : S.u2 = SquareFree.fold (2 * k + 1) (2 * I.u) := by rw [H.hu2, hSu]
  have h21 := one_le_fold_two_mul hm hu1 (by omega)
  have h2k : SquareFree.fold (2 * k + 1) (2 * I.u) ≤ k := by rw [← hu2S]; exact H.hu2_k
  refine ⟨D, hfr, (hfr _ _ hu1 huk hA1).mpr (hfree _ hR1 (Or.inl (hSu ▸ hA1))),
    (hfr _ _ h21 h2k hA2).mpr (hfree _ hR2 (Or.inr (hu2S ▸ hA2))), ?_, ?_⟩
  · intro s hs hsub
    exact hub s hs (hSu ▸ hsub)
  · intro y hy hyU s hs hsub
    exact (hunit y hy hyU).1 s hs hsub

/-- **Lemma P (B2 + B3): `INTRO(P)` preserves the invariant, `P ∉ {3, 5, 7, 9}`.** Given
`Inv_P(m)`, a selection (`SelSpec`, the H3 certificate) with `g = (N + 1) / 2` blocks and anchor
row `u`, reserving `u'` and `fold (P m) (2u')`, and an M-block on the spare row (H2), the output
carries `Inv_P(P m)` with anchor `u'`, prime-power spare-safe: the spares are two consecutive
same-orientation lifts `z, z + m` of row `u` (at most `N + 1` lifts of `u` are used and `u'`
is reserved, while `K ≥ N + 4`). -/
theorem introP_preserve (I : InvP (2 * k + 1)) {R Sf Sb : Finset ℕ} {S : SelData}
    (H : SelSpec k p e (PDecomp.ofDecomp I.decomp) R Sf Sb S) (hSu : S.u = I.u)
    (hgN : S.g = (p ^ (e - 1) + 1) / 2)
    (hR1 : anchorLift (2 * k + 1) p I.u ∈ R)
    (hR2 : SquareFree.fold (p ^ e * (2 * k + 1)) (2 * anchorLift (2 * k + 1) p I.u) ∈ R)
    {BM : Block (p ^ e * (2 * k + 1))} (hBM : IsMBlock (2 * k + 1) (p ^ e) S.v BM Sf Sb)
    (h3 : p ^ e ≠ 3) (h5 : p ^ e ≠ 5) (h7 : p ^ e ≠ 7) (h9 : p ^ e ≠ 9) :
    ∃ J : InvP (p ^ e * (2 * k + 1)), J.u = anchorLift (2 * k + 1) p I.u ∧ J.PowSafe := by
  classical
  obtain ⟨D, hfr, hfu, hfu2, hub, -⟩ := preserve_core I H hSu hR1 hR2 hBM
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hPo : Odd (p ^ e) := (odd_of_prime H.hp H.hp2).pow
  have hK := L3_K_ge H.hp H.hp2 H.he h3 h5 h7 h9
  have hK1 : 1 ≤ (p ^ e - 1) / 2 := by omega
  have hu1 := I.hu.1
  have huk : I.u ≤ k := by have := I.hu.2.1; omega
  obtain ⟨hA1, hA2, -, -, -, -, hAne⟩ := persist_anchor (m := 2 * k + 1) hm
    (by have := H.hk; omega)
    H.hp H.hp2 H.hpm H.he hK1 hu1 (by omega) (coprime_of_isFree I.hu)
  have hNo : Odd (p ^ (e - 1)) := (odd_of_prime H.hp H.hp2).pow
  set Bad := (lifts (2 * k + 1) (p ^ e) I.u).filter D.Uses ∪ {(anchorLift (2 * k + 1) p I.u)}
    with hBad
  have hBc : Bad.card < (p ^ e - 1) / 2 := by
    have h1 := hub _ (fun z hz => (mem_filter.mp hz).2) (filter_subset _ _)
    have h2 := card_union_le ((lifts (2 * k + 1) (p ^ e) I.u).filter D.Uses)
      {(anchorLift (2 * k + 1) p I.u)}
    rw [card_singleton, ← hBad] at h2
    obtain ⟨t, ht⟩ := hNo
    rw [ht] at hgN hK
    have : 2 * S.g = 2 * t + 2 := by rw [hgN]; omega
    omega
  obtain ⟨o, c, hv0, hv1, hb0, hb1⟩ := exists_consec_free hm hu1 (by omega) Bad hBc
  have hz0 := liftO_mem_lifts (m := 2 * k + 1) (y := I.u) hv0
  have hz1 := liftO_mem_lifts (m := 2 * k + 1) (y := I.u) hv1
  have hsucc := liftO_succ hm (y := I.u) (by omega) hv0.2
  have hfree : ∀ z ∈ lifts (2 * k + 1) (p ^ e) I.u, z ∉ Bad →
      D.IsFree z ∧ z ≠ (anchorLift (2 * k + 1) p I.u) := fun z hz hzB =>
    ⟨(hfr _ _ hu1 huk hz).mpr fun hU => hzB (mem_union_left _ (mem_filter.mpr ⟨hz, hU⟩)),
      fun h => hzB (mem_union_right _ (mem_singleton.mpr h))⟩
  have h21 := one_le_fold_two_mul hm hu1 (by omega)
  have hmk : 2 * (((2 * k + 1) - 1) / 2) + 1 = (2 * k + 1) := by omega
  have h2k : SquareFree.fold (2 * k + 1) (2 * I.u) ≤ ((2 * k + 1) - 1) / 2 := by
    have := (anchor (k := ((2 * k + 1) - 1) / 2) (u := I.u) (by have := H.hk; omega) hu1 (by omega)
      (by rw [hmk]; exact coprime_of_isFree I.hu)).2.2.1
    rwa [hmk] at this
  have hne2 : ∀ z ∈ lifts (2 * k + 1) (p ^ e) I.u,
      z ≠ SquareFree.fold (p ^ e * (2 * k + 1)) (2 * (anchorLift (2 * k + 1) p I.u)) :=
    fun z hz => ne_of_mem_lifts hm hu1 (by omega) h21 h2k
      (Ne.symm I.huu') hz hA2
  have hS : SpareSafeP (p ^ e * (2 * k + 1)) (liftO (2 * k + 1) I.u o c)
      (some (liftO (2 * k + 1) I.u o (c + 1))) :=
    spareSafeP_of_sub (m₀ := 2 * k + 1) (δ := 1) le_rfl (by omega) (dvd_mul_left (2 * k + 1) _)
      (by rw [hsucc, one_mul])
  obtain ⟨hF0, hN0⟩ := hfree _ hz0 hb0
  obtain ⟨hF1, hN1⟩ := hfree _ hz1 hb1
  refine ⟨mkInvP D (anchorLift (2 * k + 1) p I.u) _ _ hfu hfu2 hAne hF0 hF1 hN0 (hne2 _ hz0) hN1
    (hne2 _ hz1)
    (by rw [hsucc]; omega) hS, rfl, hS⟩

/-- **Lemma P for small `P`** (`K ≤ 10`, e.g. `P ∈ {5, 7, 9}`). The spares are two free forward
lifts of an unused unit row `y` (at most `g` forward lifts of `y` are used and `g + 1 ≤ K`);
they differ by `δ (2 * k + 1)` with `1 ≤ δ ≤ K ≤ 10`. -/
theorem introP_preserve_small (I : InvP (2 * k + 1)) {R Sf Sb : Finset ℕ} {S : SelData}
    (H : SelSpec k p e (PDecomp.ofDecomp I.decomp) R Sf Sb S) (hSu : S.u = I.u)
    (hR1 : anchorLift (2 * k + 1) p I.u ∈ R)
    (hR2 : SquareFree.fold (p ^ e * (2 * k + 1)) (2 * anchorLift (2 * k + 1) p I.u) ∈ R)
    {BM : Block (p ^ e * (2 * k + 1))} (hBM : IsMBlock (2 * k + 1) (p ^ e) S.v BM Sf Sb)
    (hgK : S.g + 1 ≤ (p ^ e - 1) / 2) (hK10 : (p ^ e - 1) / 2 ≤ 10)
    {y : ℕ} (hy : S.IsUnit k y) (hyU : ¬ I.decomp.Uses y) :
    ∃ J : InvP (p ^ e * (2 * k + 1)), J.u = anchorLift (2 * k + 1) p I.u ∧ J.PowSafe := by
  classical
  obtain ⟨D, hfr, hfu, hfu2, -, hunit⟩ := preserve_core I H hSu hR1 hR2 hBM
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hu1 := I.hu.1
  have huk : I.u ≤ k := by have := I.hu.2.1; omega
  obtain ⟨hA1, hA2, -, -, -, -, hAne⟩ := persist_anchor (m := 2 * k + 1) hm
    (by have := H.hk; omega)
    H.hp H.hp2 H.hpm H.he (by omega) hu1 (by omega) (coprime_of_isFree I.hu)
  set Bad := (fwdLifts (2 * k + 1) (p ^ e) y).filter D.Uses with hBad
  have hBc : (Bad.filter (· ∈ fwdLifts (2 * k + 1) (p ^ e) y)).card ≤ S.g :=
    (card_le_card (filter_subset _ _)).trans
      (hunit y hy hyU _ (fun z hz => (mem_filter.mp hz).2) (filter_subset _ _))
  obtain ⟨c, c', hcc', hc', hb, hb'⟩ := exists_two_free_fwd Bad hBc hgK (by omega)
  have hy1 := hy.1
  have hyk := hy.2.1
  have hz : ∀ {d}, d ≤ (p ^ e - 1) / 2 →
      fwdLift (2 * k + 1) y d ∈ lifts (2 * k + 1) (p ^ e) y := fun hd =>
    mem_lifts.mpr (Or.inl ⟨_, hd, rfl⟩)
  have hfree : ∀ {d}, d ≤ (p ^ e - 1) / 2 → fwdLift (2 * k + 1) y d ∉ Bad →
      D.IsFree (fwdLift (2 * k + 1) y d) :=
    fun hd hdB => (hfr _ _ hy1 hyk (hz hd)).mpr fun hU =>
      hdB (mem_filter.mpr ⟨mem_image.mpr ⟨_, mem_range.mpr (by omega), rfl⟩, hU⟩)
  have h21 := one_le_fold_two_mul hm hu1 (by omega)
  have hu2S : S.u2 = SquareFree.fold (2 * k + 1) (2 * I.u) := by rw [H.hu2, hSu]
  have h2k : SquareFree.fold (2 * k + 1) (2 * I.u) ≤ k := by rw [← hu2S]; exact H.hu2_k
  have hneu : ∀ {d}, d ≤ (p ^ e - 1) / 2 →
      fwdLift (2 * k + 1) y d ≠ (anchorLift (2 * k + 1) p I.u) := fun hd =>
    ne_of_mem_lifts hm hy1 (by omega) hu1 (by omega) (fun h => hy.2.2.1 (h.trans hSu.symm))
      (hz hd) hA1
  have hneu2 : ∀ {d}, d ≤ (p ^ e - 1) / 2 → fwdLift (2 * k + 1) y d ≠
      SquareFree.fold (p ^ e * (2 * k + 1)) (2 * (anchorLift (2 * k + 1) p I.u)) :=
    fun hd => ne_of_mem_lifts hm hy1 (by omega) h21 (by omega)
      (fun h => hy.2.2.2.1 (h.trans hu2S.symm)) (hz hd) hA2
  have hdiff : fwdLift (2 * k + 1) y c' = fwdLift (2 * k + 1) y c + (c' - c) * (2 * k + 1) := by
    unfold fwdLift
    rw [Nat.sub_mul]
    have : c * (2 * k + 1) ≤ c' * (2 * k + 1) := Nat.mul_le_mul_right (2 * k + 1) hcc'.le
    omega
  have hS : SpareSafeP (p ^ e * (2 * k + 1)) (fwdLift (2 * k + 1) y c)
      (some (fwdLift (2 * k + 1) y c')) :=
    spareSafeP_of_sub (m₀ := 2 * k + 1) (δ := c' - c) (by omega) (by omega)
      (dvd_mul_left (2 * k + 1) _) hdiff
  have hne : fwdLift (2 * k + 1) y c' ≠ fwdLift (2 * k + 1) y c := by
    rw [hdiff]
    have : 0 < (c' - c) * (2 * k + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  refine ⟨mkInvP D (anchorLift (2 * k + 1) p I.u) _ _ hfu hfu2 hAne (hfree (by omega) hb)
    (hfree hc' hb') (hneu (by omega))
    (hneu2 (by omega)) (hneu hc') (hneu2 hc') hne hS, rfl, hS⟩

end Preserve

end AutoMath.OpenDiscovery.AllOdd
