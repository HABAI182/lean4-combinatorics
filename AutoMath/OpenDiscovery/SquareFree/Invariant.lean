import AutoMath.OpenDiscovery.SquareFree.Intro

/-!
# The invariant `Inv_SF` and its preservation under `INTRO(p)`

`Inv_SF(m)` (`InvSF m`) bundles a decomposition `D(m)` with

* an anchor: free rows `u` and `u' = fold m (2u)`;
* a spare `v` and an optional second spare `g`, free and distinct from `u, u'` and each other;
* **spare-safety** (`SpareSafe`): for every prime `p ≥ 11` with `p ∤ m`, at least one of the
  spares is not divisible by `p`. It holds when `v < 11` (`spareSafe_of_lt_eleven`), or when
  `g - v = δ · m₀` with `1 ≤ δ ≤ 3` and `m₀ ∣ m` (`spareSafe_of_diff_mul_dvd`).

## Main results

* `intro_prime_ge_11` — **Theorems 3.1 and 3.2** for `p ≥ 11`: `INTRO(p)` applies to
  `Inv_SF(m)` (M-row `v` if `p ∤ v`, else `g`; gcd fix on `u`) and yields `Inv_SF(pm)`.
* `intro_seven_preserve`, `intro_five_preserve` — the same for `p = 7` (M-row with
  `v m⁻¹ ≡ 5 (mod 7)`) and `p = 5` (M-row with `v m⁻¹ ≡ 4 (mod 5)`, gcd fix on a fourth free
  row `g`).

The new anchor `u*` is a lift of `u` such that `u*` and `fold (pm) (2u*)` are free: doubling and
folding is injective on the lifts of `u`, so at most `1 + 2` of the `p - 1 ≥ 4` lifts of `u`
prime to `p` are excluded (`exists_new_anchor`). The new spares are two free lifts of the same
orientation of one row, with parameters `c ≤ 3`, so they differ by `δ m` with `1 ≤ δ ≤ 3`
(`exists_spare_pair`, a pigeonhole argument).
-/

namespace AutoMath.OpenDiscovery.SquareFree

open Finset

/-! ### Spare-safety -/

/-- For every prime `p ≥ 11` with `p ∤ m`, one of the spares `v`, `g` is not divisible by `p`. -/
def SpareSafe (m v : ℕ) (g? : Option ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → ¬ p ∣ m → ¬ p ∣ v ∨ ∃ g, g? = some g ∧ ¬ p ∣ g

/-- A spare `v ∈ [1, 10]` is safe on its own. -/
theorem spareSafe_of_lt_eleven {m v : ℕ} (g? : Option ℕ) (hv : 1 ≤ v ∧ v < 11) :
    SpareSafe m v g? := fun _ _ hp11 _ => Or.inl fun h => by
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Two spares differing by `δ m₀`, `1 ≤ δ ≤ 3`, `m₀ ∣ m`, are safe. -/
theorem spareSafe_of_diff_mul_dvd {m v g : ℕ} (_hvg : v < g)
    (h : ∃ δ m₀, 1 ≤ δ ∧ δ ≤ 3 ∧ m₀ ∣ m ∧ g - v = δ * m₀) : SpareSafe m v (some g) := by
  obtain ⟨δ, m₀, hδ1, hδ3, hm₀, he⟩ := h
  intro p hp hp11 hpm
  by_cases hv : p ∣ v
  · refine Or.inr ⟨g, rfl, fun hg => ?_⟩
    have hd : p ∣ δ * m₀ := he ▸ Nat.dvd_sub hg hv
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · exact hpm (h.trans hm₀)
  · exact Or.inl hv

/-! ### The invariant -/

/-- **`Inv_SF(m)`**: a decomposition of `T_m` with an anchor `u, u' = fold m (2u)` and spares
`v`, `g?`, pairwise distinct free rows, satisfying spare-safety. -/
structure InvSF (m : ℕ) where
  /-- the decomposition `D(m)` -/
  decomp : Decomp m
  /-- the anchor row -/
  u : ℕ
  /-- the first spare -/
  v : ℕ
  /-- the optional second spare -/
  g? : Option ℕ
  hu : decomp.IsFree u
  hu' : decomp.IsFree (fold m (2 * u))
  hv : decomp.IsFree v
  hvu : v ≠ u
  hvu' : v ≠ fold m (2 * u)
  hg : ∀ g, g? = some g → decomp.IsFree g ∧ g ≠ u ∧ g ≠ fold m (2 * u) ∧ g ≠ v
  hsafe : SpareSafe m v g?

/-! ### Counting lifts -/

section Counting

variable {m p y : ℕ}

theorem ne_of_mem_lifts (hm : Odd m) {y' z z' : ℕ} (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2)
    (hy1' : 1 ≤ y') (hyk' : y' ≤ (m - 1) / 2) (hne : y ≠ y') (hz : z ∈ lifts m p y)
    (hz' : z' ∈ lifts m p y') : z ≠ z' := fun h =>
  hne ((fold_of_mem_lifts hm hy1 hyk hz).symm.trans (h ▸ fold_of_mem_lifts hm hy1' hyk' hz'))

/-- **The new anchor.** If all lifts of `u` prime to `p` except `s` are free, and all lifts of
`u' = fold m (2u)` prime to `p` except `s', t'` are free, then some lift `a` of `u` prime to `p`
has `a` and `fold (pm) (2a)` free. -/
theorem exists_new_anchor (hm : Odd m) (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : ¬ p ∣ m)
    {u : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ (m - 1) / 2) {D' : Decomp (p * m)} {s s' t' : ℕ}
    (hO1 : ∀ z ∈ lifts m p u, ¬ p ∣ z → z ≠ s → D'.IsFree z)
    (hO2 : ∀ z ∈ lifts m p (fold m (2 * u)), ¬ p ∣ z → z ≠ s' → z ≠ t' → D'.IsFree z) :
    ∃ a ∈ lifts m p u, ¬ p ∣ a ∧ D'.IsFree a ∧ D'.IsFree (fold (p * m) (2 * a)) := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hpo := hp.odd_of_ne_two hp2
  set f : ℕ → ℕ := fun x => fold (p * m) (2 * x) with hf
  set T := (lifts m p u).filter (fun x => ¬ p ∣ x) with hT
  have hcard : T.card = p - 1 := card_filter_not_dvd_lifts hp hp2 hpm hm hu1 huk
  have hinj := injOn_fold_two_mul_lifts hpo hm hu1 huk
  by_contra hno
  have hbad : ∀ x ∈ T, x = s ∨ f x = s' ∨ f x = t' := by
    intro x hx
    obtain ⟨hxl, hxp⟩ := mem_filter.mp hx
    by_contra hc
    refine hno ⟨x, hxl, hxp, hO1 x hxl hxp (fun h => hc (Or.inl h)), ?_⟩
    have hxH := (mem_Icc_of_mem_lifts hm hpo hu1 huk hxl).2
    exact hO2 _ (mapsTo_fold_two_mul hpo hm hu1 huk hxl)
      (fun h => hxp ((dvd_fold_two_mul_iff hp hp2 hm hxH).mp h))
      (fun h => hc (Or.inr (Or.inl h))) (fun h => hc (Or.inr (Or.inr h)))
  have hone : ∀ w, (T.filter (fun x => f x = w)).card ≤ 1 := fun w =>
    card_le_one.mpr fun x hx x' hx' => hinj (mem_coe.mpr (mem_filter.mp (mem_filter.mp hx).1).1)
      (mem_coe.mpr (mem_filter.mp (mem_filter.mp hx').1).1)
      ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm)
  have hsub : T ⊆ ({s} ∪ T.filter (fun x => f x = s')) ∪ T.filter (fun x => f x = t') := by
    intro x hx
    rcases hbad x hx with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_singleton] at hle
  have := hone s'
  have := hone t'
  omega

/-- **Pigeonhole for spares.** Among the lifts of `y` with parameter `c ≤ N` (`N ≤ min (h, 3)`),
at least `3` avoid a set `E` of size `≤ 2N - 2`, so two of them have the same orientation; they
differ by `δ m` with `1 ≤ δ ≤ 3`. -/
theorem exists_spare_pair (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {N : ℕ}
    (hN : N ≤ (p - 1) / 2) (hN3 : N ≤ 3) (E : Finset ℕ) (hE : E.card + 3 ≤ 2 * N + 1) :
    ∃ a b, a ∈ lifts m p y ∧ b ∈ lifts m p y ∧ a ∉ E ∧ b ∉ E ∧ a < b ∧
      ∃ δ, 1 ≤ δ ∧ δ ≤ 3 ∧ b - a = δ * m := by
  classical
  have hm' := Nat.odd_iff.mp hm
  have hm0 : 0 < m := by omega
  set Fs := (range (N + 1)).filter (fun c => fwdLift m y c ∉ E) with hFs
  set Fc := (range (N + 1)).filter (fun c => fwdLift m y c ∈ E) with hFc
  set Bs := (Icc 1 N).filter (fun c => bwdLift m y c ∉ E) with hBs
  set Bc := (Icc 1 N).filter (fun c => bwdLift m y c ∈ E) with hBc
  have h1 : Fc.card + Fs.card = N + 1 := by
    rw [hFc, hFs, card_filter_add_card_filter_not, card_range]
  have h2 : Bc.card + Bs.card = N := by
    rw [hBc, hBs, card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  have h3 : Fc.card + Bc.card ≤ E.card := by
    have hinjF : Set.InjOn (fwdLift m y) (Fc : Set ℕ) := fun c _ c' _ h =>
      (fwdLift_inj (by omega) (by omega) h).2
    have hinjB : Set.InjOn (bwdLift m y) (Bc : Set ℕ) := fun c hc c' hc' h => by
      have hc1 := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hc)).1).1
      have hc1' := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hc')).1).1
      exact (bwdLift_inj hy1 (by omega) hy1 (by omega) hc1 hc1' h).2
    have hdisj : Disjoint (Fc.image (fwdLift m y)) (Bc.image (bwdLift m y)) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨c, -, rfl⟩ := mem_image.mp hz
      obtain ⟨c', hc', h⟩ := mem_image.mp hz'
      have hc1' := (mem_Icc.mp (mem_filter.mp hc').1).1
      exact fwdLift_ne_bwdLift hm hyk hy1 hyk hc1' h.symm
    have hsub : Fc.image (fwdLift m y) ∪ Bc.image (bwdLift m y) ⊆ E := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hc).2
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hc).2
    have := card_le_card hsub
    rwa [card_union_of_disjoint hdisj, card_image_of_injOn hinjF,
      card_image_of_injOn hinjB] at this
  by_cases hF : 1 < Fs.card
  · obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := one_lt_card.mp hF
    have hc₁' := mem_range.mp (mem_filter.mp hc₁).1
    have hc₂' := mem_range.mp (mem_filter.mp hc₂).1
    have mk : ∀ {a b : ℕ}, a ∈ Fs → b ∈ Fs → a < b → ∃ a' b', a' ∈ lifts m p y ∧
        b' ∈ lifts m p y ∧ a' ∉ E ∧ b' ∉ E ∧ a' < b' ∧
        ∃ δ, 1 ≤ δ ∧ δ ≤ 3 ∧ b' - a' = δ * m := by
      intro a b ha hb hab
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      have hlt := Nat.mul_lt_mul_of_pos_right hab hm0
      have hsub := Nat.sub_mul b a m
      refine ⟨fwdLift m y a, fwdLift m y b, mem_lifts.mpr (Or.inl ⟨a, by omega, rfl⟩),
        mem_lifts.mpr (Or.inl ⟨b, by omega, rfl⟩), (mem_filter.mp ha).2, (mem_filter.mp hb).2,
        ?_, b - a, by omega, by omega, ?_⟩
      · unfold fwdLift
        omega
      · unfold fwdLift
        omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact mk hc₁ hc₂ h
    · exact mk hc₂ hc₁ h
  · have hB : 1 < Bs.card := by omega
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := one_lt_card.mp hB
    have mk : ∀ {a b : ℕ}, a ∈ Bs → b ∈ Bs → a < b → ∃ a' b', a' ∈ lifts m p y ∧
        b' ∈ lifts m p y ∧ a' ∉ E ∧ b' ∉ E ∧ a' < b' ∧
        ∃ δ, 1 ≤ δ ∧ δ ≤ 3 ∧ b' - a' = δ * m := by
      intro a b ha hb hab
      have ha' := mem_Icc.mp (mem_filter.mp ha).1
      have hb' := mem_Icc.mp (mem_filter.mp hb).1
      have hlt := Nat.mul_lt_mul_of_pos_right hab hm0
      have hsub := Nat.sub_mul b a m
      have hya := bwdLift_add (m := m) (y := y) (c := a) (by omega) ha'.1
      have hyb := bwdLift_add (m := m) (y := y) (c := b) (by omega) hb'.1
      refine ⟨bwdLift m y a, bwdLift m y b,
        mem_lifts.mpr (Or.inr ⟨a, ha'.1, by omega, rfl⟩),
        mem_lifts.mpr (Or.inr ⟨b, hb'.1, by omega, rfl⟩), (mem_filter.mp ha).2,
        (mem_filter.mp hb).2, by omega, b - a, by omega, by omega, by omega⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact mk hc₁ hc₂ h
    · exact mk hc₂ hc₁ h

end Counting

/-! ### Preservation (Theorem 3.2) -/

/-- **Theorem 3.2 (preservation), common part.** From the lift accounting of `INTRO(p)` on the
anchor rows, and either `p ≥ 7` (spares among the lifts of `u`) or a free row `y ∉ {u, u'}` with
at most one non-A lift used (spares among the lifts of `y`), build `Inv_SF(pm)`. -/
theorem inv_of_intro {m p : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpm : ¬ p ∣ m)
    {D' : Decomp (p * m)} {u y : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ (m - 1) / 2)
    (hO1 : ∃ s, ∀ z ∈ lifts m p u, ¬ p ∣ z → z ≠ s → D'.IsFree z)
    (hO2 : ∃ s t, ∀ z ∈ lifts m p (fold m (2 * u)), ¬ p ∣ z → z ≠ s → z ≠ t → D'.IsFree z)
    (hcop : Nat.Coprime u m)
    (hspare : (7 ≤ p ∧ y = u) ∨ (1 ≤ y ∧ y ≤ (m - 1) / 2 ∧ y ≠ u ∧ y ≠ fold m (2 * u) ∧
      ∃ s, ∀ z ∈ lifts m p y, ¬ p ∣ z → z ≠ s → D'.IsFree z)) :
    Nonempty (InvSF (p * m)) := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hpo := hp.odd_of_ne_two hp2
  have hm' := Nat.odd_iff.mp hm
  obtain ⟨s, hs⟩ := hO1
  obtain ⟨s', t', hst⟩ := hO2
  -- the rows `u` and `u'`
  have hk2 : 2 ≤ (m - 1) / 2 := by omega
  have hu'1 := one_le_fold_two_mul hm hu1 huk
  have hu'k := fold_le hm (2 * u)
  have hk' : 2 ≤ (m - 1) / 2 → m = 2 * ((m - 1) / 2) + 1 := fun _ => by omega
  have huu' : u ≠ fold m (2 * u) := by
    have := (anchor (k := (m - 1) / 2) hk2 hu1 huk (by rw [← hk' hk2]; exact hcop)).1
    rwa [← hk' hk2] at this
  obtain ⟨a, ha, hpa, hfa, hffa⟩ := exists_new_anchor hm hp hp5 hpm hu1 huk hs hst
  have hfal : fold (p * m) (2 * a) ∈ lifts m p (fold m (2 * u)) :=
    mapsTo_fold_two_mul hpo hm hu1 huk ha
  -- the spares
  obtain ⟨b₁, b₂, hfb₁, hfb₂, hne₁, hne₂, hne₁', hne₂', hlt, δ, hδ1, hδ3, he⟩ :
      ∃ b₁ b₂, D'.IsFree b₁ ∧ D'.IsFree b₂ ∧ b₁ ≠ a ∧ b₂ ≠ a ∧
        b₁ ≠ fold (p * m) (2 * a) ∧ b₂ ≠ fold (p * m) (2 * a) ∧ b₁ < b₂ ∧
        ∃ δ, 1 ≤ δ ∧ δ ≤ 3 ∧ b₂ - b₁ = δ * m := by
    rcases hspare with ⟨hp7, rfl⟩ | ⟨hy1, hyk, hyu, hyu', s₀, hs₀⟩
    · obtain ⟨A, ⟨hA, hpA⟩, -⟩ := existsUnique_dvd_lifts hp hp2 hpm hm hu1 huk
      have hE : ({A, s, a} : Finset ℕ).card + 3 ≤ 2 * 3 + 1 := by
        have := card_le_three (a := A) (b := s) (c := a)
        omega
      obtain ⟨b₁, b₂, hb₁, hb₂, hE₁, hE₂, hlt, hδ⟩ := exists_spare_pair (p := p) hm hu1 huk
        (N := 3) (by omega) le_rfl {A, s, a} hE
      have hfree : ∀ {b}, b ∈ lifts m p y → b ∉ ({A, s, a} : Finset ℕ) → D'.IsFree b := by
        intro b hb hE
        simp only [mem_insert, mem_singleton, not_or] at hE
        refine hs b hb (fun hpb => hE.1 ?_) hE.2.1
        exact dvd_lifts_unique hp hp2 hpm hm hu1 huk hb hA hpb hpA
      have hnotin : ∀ {b}, b ∉ ({A, s, a} : Finset ℕ) → b ≠ a := fun hE h =>
        hE (by rw [h]; simp)
      refine ⟨b₁, b₂, hfree hb₁ hE₁, hfree hb₂ hE₂, hnotin hE₁, hnotin hE₂,
        ne_of_mem_lifts hm hu1 huk hu'1 hu'k huu' hb₁ hfal,
        ne_of_mem_lifts hm hu1 huk hu'1 hu'k huu' hb₂ hfal, hlt, hδ⟩
    · obtain ⟨A, ⟨hA, hpA⟩, -⟩ := existsUnique_dvd_lifts hp hp2 hpm hm hy1 hyk
      have hE : ({A, s₀} : Finset ℕ).card + 3 ≤ 2 * 2 + 1 := by
        have := card_le_two (a := A) (b := s₀)
        omega
      obtain ⟨b₁, b₂, hb₁, hb₂, hE₁, hE₂, hlt, hδ⟩ := exists_spare_pair (p := p) hm hy1 hyk
        (N := 2) (by omega) (by omega) {A, s₀} hE
      have hfree : ∀ {b}, b ∈ lifts m p y → b ∉ ({A, s₀} : Finset ℕ) → D'.IsFree b := by
        intro b hb hE
        simp only [mem_insert, mem_singleton, not_or] at hE
        refine hs₀ b hb (fun hpb => hE.1 ?_) hE.2
        exact dvd_lifts_unique hp hp2 hpm hm hy1 hyk hb hA hpb hpA
      refine ⟨b₁, b₂, hfree hb₁ hE₁, hfree hb₂ hE₂,
        ne_of_mem_lifts hm hy1 hyk hu1 huk hyu hb₁ ha,
        ne_of_mem_lifts hm hy1 hyk hu1 huk hyu hb₂ ha,
        ne_of_mem_lifts hm hy1 hyk hu'1 hu'k hyu' hb₁ hfal,
        ne_of_mem_lifts hm hy1 hyk hu'1 hu'k hyu' hb₂ hfal, hlt, hδ⟩
  have hg : ∀ g, some b₂ = some g → D'.IsFree g ∧ g ≠ a ∧ g ≠ fold (p * m) (2 * a) ∧
      g ≠ b₁ := by
    intro g hg
    obtain rfl := Option.some.inj hg
    exact ⟨hfb₂, hne₂, hne₂', Nat.ne_of_gt hlt⟩
  exact ⟨⟨D', a, b₁, some b₂, hfa, hffa, hfb₁, hne₁, hne₁', hg,
    spareSafe_of_diff_mul_dvd hlt ⟨δ, m, hδ1, hδ3, dvd_mul_left m p, he⟩⟩⟩

/-- **Theorems 3.1 and 3.2 for `p ≥ 11`.** `INTRO(p)` applies to every `Inv_SF(m)` and
produces `Inv_SF(pm)`. The M-row is `v` if `p ∤ v`, else the spare `g` (spare-safety). -/
theorem intro_prime_ge_11 {m p : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m)
    (hp : p.Prime) (hp11 : 11 ≤ p) (hpm : ¬ p ∣ m) (I : InvSF m) :
    Nonempty (InvSF (p * m)) := by
  obtain ⟨w, hw, hwu, hwu', hpw⟩ : ∃ w, I.decomp.IsFree w ∧ w ≠ I.u ∧
      w ≠ fold m (2 * I.u) ∧ ¬ p ∣ w := by
    rcases I.hsafe p hp hp11 hpm with h | ⟨g, hg, hpg⟩
    · exact ⟨I.v, I.hv, I.hvu, I.hvu', h⟩
    · obtain ⟨h1, h2, h3, -⟩ := I.hg g hg
      exact ⟨g, h1, h2, h3, hpg⟩
  obtain ⟨hw1, hwk, -⟩ := Decomp.isFree_iff.mp hw
  have hM : MBlockSpec m p w :=
    exists_mBlock_of_prime_ge_11 m p w hm_odd (by omega) hp hp11 hpm hw1 hwk hw.coprime hpw
  obtain ⟨D', h1, h2, -⟩ := exists_introDecomp (g := 0) hm_odd hm5 hp (by omega) hpm I.decomp
    I.hu I.hu' hw hwu hwu' hM (Or.inl (by omega))
  obtain ⟨hu1, huk, -⟩ := Decomp.isFree_iff.mp I.hu
  exact inv_of_intro hm_odd hm5 hp (by omega) hpm hu1 huk h1 h2 I.hu.coprime
    (Or.inl ⟨by omega, rfl⟩)

/-- **Preservation for `p = 7`.** If `v · m⁻¹ ≡ 5 (mod 7)`, `INTRO(7)` with M-row `v` produces
`Inv_SF(7m)`. -/
theorem intro_seven_preserve {m : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m) (hpm : ¬ 7 ∣ m)
    (D : Decomp m) {u v : ℕ} (hu : D.IsFree u) (hu' : D.IsFree (fold m (2 * u)))
    (hv : D.IsFree v) (hvu : v ≠ u) (hvu' : v ≠ fold m (2 * u))
    (hw : (v : ZMod 7) * (m : ZMod 7)⁻¹ = 5) : Nonempty (InvSF (7 * m)) := by
  have hp : Nat.Prime 7 := by decide
  obtain ⟨hv1, hvk, -⟩ := Decomp.isFree_iff.mp hv
  have hM : MBlockSpec m 7 v :=
    exists_mBlock_seven m v hm_odd (by omega) hpm hv1 hvk hv.coprime hw
  obtain ⟨D', h1, h2, -⟩ := exists_introDecomp (g := 0) hm_odd hm5 hp (by omega) hpm D hu hu'
    hv hvu hvu' hM (Or.inl le_rfl)
  obtain ⟨hu1, huk, -⟩ := Decomp.isFree_iff.mp hu
  exact inv_of_intro hm_odd hm5 hp (by omega) hpm hu1 huk h1 h2 hu.coprime
    (Or.inl ⟨le_rfl, rfl⟩)

/-- **Preservation for `p = 5`.** If `v · m⁻¹ ≡ 4 (mod 5)` and `g` is a fourth free row,
`INTRO(5)` with M-row `v` and gcd fix on `g` produces `Inv_SF(5m)`; the new spares are lifts
of `g`. -/
theorem intro_five_preserve {m : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m) (hpm : ¬ 5 ∣ m)
    (D : Decomp m) {u v g : ℕ} (hu : D.IsFree u) (hu' : D.IsFree (fold m (2 * u)))
    (hv : D.IsFree v) (hvu : v ≠ u) (hvu' : v ≠ fold m (2 * u))
    (hw : (v : ZMod 5) * (m : ZMod 5)⁻¹ = 4) (hg : D.IsFree g) (hgu : g ≠ u)
    (hgu' : g ≠ fold m (2 * u)) (hgv : g ≠ v) : Nonempty (InvSF (5 * m)) := by
  have hp : Nat.Prime 5 := by decide
  obtain ⟨hv1, hvk, -⟩ := Decomp.isFree_iff.mp hv
  have hM : MBlockSpec m 5 v :=
    exists_mBlock_five m v hm_odd (by omega) hpm hv1 hvk hv.coprime hw
  obtain ⟨D', h1, h2, h3⟩ := exists_introDecomp hm_odd hm5 hp le_rfl hpm D hu hu' hv hvu hvu'
    hM (Or.inr ⟨hg, hgu, hgu', hgv⟩)
  obtain ⟨hu1, huk, -⟩ := Decomp.isFree_iff.mp hu
  obtain ⟨hg1, hgk, -⟩ := Decomp.isFree_iff.mp hg
  exact inv_of_intro hm_odd hm5 hp le_rfl hpm hu1 huk h1 h2 hu.coprime
    (Or.inr ⟨hg1, hgk, hgu, hgu', h3 g hg hgu hgu' hgv⟩)

end AutoMath.OpenDiscovery.SquareFree
