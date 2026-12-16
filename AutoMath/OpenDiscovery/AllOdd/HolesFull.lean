import AutoMath.OpenDiscovery.AllOdd.SelBuild
import AutoMath.OpenDiscovery.AllOdd.Holes
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Two prime powers: `INTRO(P)` on `D(Q)^holes` and the hole filling

Let `Q = q ^ b < P = p ^ a` (`p ≠ q` odd primes, `a, b ≥ 2`), `n = P Q`. This file runs
`INTRO(P)` on the base `D(Q)^holes` (`holesBase`) without selection hypotheses
(`introP_unconditional`, anchor `(1, 2)`, spare `v = 3`, or `v = 4` when `q = 3`, reserved
anchor pair `{1, 2}`), and fills the remaining holes class by class with constant-residue
`p`-blocks (`exists_pTiling`, `pBlock_good`), completing the decomposition
(`exists_decomp_of_fill'`) and the invariant `Inv_P(n)` (anchor `(1, 2)`, spares two consecutive
free lifts of row `1`).

The supply of units used for the `p`-blocks is the set of free lifts of the *supply rows*: unit
rows of `T_Q` other than `1, 2, v`. The class counts are the per-row bounds of Lemma L1′
(`(N ± 1) / 2` lifts per orientation and class modulo `p`) and L1″ (`⌈(K + 1) / p²⌉` per
orientation and class modulo `p²`), and the orientation lemma (the lifts of a unit row in one
class modulo `q` all have the same orientation). They give the explicit sufficient condition
`HolesSupply p q a b` (an inequality between natural numbers).

## Main results

* `exists_decomp_of_fill'` — completing a decomposition with holes when the holes already used
  by the decomposition need no tile.
* `HolesSupply` — the explicit supply inequality.
* `holes_invP_of_supply` — **`Inv_P(P Q)` from the supply inequality.**

The condition `HolesSupply` is cruder than the blueprint's `PL1`/`FB` (which also use the rows
`u, u₂` with the top-window bound `U₂`); in particular it fails for `Q = 9` (no supply row).
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### Completing a decomposition with holes -/

section Fill'

/-- **Completing a decomposition with holes** (variant of `exists_decomp_of_fill`): only the
holes not already used by `D` must be covered by the family. -/
theorem exists_decomp_of_fill' {n : ℕ} {Hol : ℕ → Prop} (D : PDecomp n Hol)
    (L : List (Finset ℕ)) (hpw : L.Pairwise Disjoint)
    (hblk : ∀ S ∈ L, ∃ B : Block n, B.Good ∧ ∀ x, (∃ r, B.step r = x) ↔ x ∈ S)
    (hdisj : ∀ S ∈ L, ∀ x ∈ S, ¬ D.Uses x)
    (hcov : ∀ x ∈ Icc 1 ((n - 1) / 2), ¬ Nat.Coprime x n → Hol x → ¬ D.Uses x →
      ∃ S ∈ L, x ∈ S) :
    ∃ D' : Decomp n, ∀ y, D'.Uses y ↔ D.Uses y ∨ ∃ S ∈ L, y ∈ S := by
  classical
  have hb : ∀ i : Fin L.length, ∃ B : Block n, B.Good ∧ ∀ x, (∃ r, B.step r = x) ↔ x ∈ L.get i :=
    fun i => hblk _ (List.get_mem _ _)
  choose G hGg hGr using hb
  refine ⟨{ ι := D.ι ⊕ Fin L.length
            blk := fun o => o.elim D.blk G
            good := fun o => by cases o with
              | inl i => exact D.good i
              | inr j => exact hGg j
            cov := fun x hx hxn => ?_
            disj := ?_ }, fun y => ?_⟩
  · by_cases hU : D.Uses x
    · obtain ⟨i, r, hr⟩ := hU
      exact ⟨Sum.inl i, r, hr⟩
    by_cases hH : Hol x
    · obtain ⟨S, hS, hxS⟩ := hcov x hx hxn hH hU
      obtain ⟨j, rfl⟩ := List.get_of_mem hS
      obtain ⟨r, hr⟩ := (hGr j x).mpr hxS
      exact ⟨Sum.inr j, r, hr⟩
    · obtain ⟨i, r, hr⟩ := D.cov x hx hxn hH
      exact ⟨Sum.inl i, r, hr⟩
  · intro o o' r r' h
    cases o with
    | inl i =>
      cases o' with
      | inl i' => exact congrArg Sum.inl (D.disj i i' r r' h)
      | inr j' =>
        exact absurd ⟨i, r, rfl⟩ (hdisj _ (List.get_mem _ _) _ ((hGr j' _).mp ⟨r', h.symm⟩))
    | inr j =>
      cases o' with
      | inl i' =>
        exact absurd ⟨i', r', rfl⟩ (hdisj _ (List.get_mem _ _) _ ((hGr j _).mp ⟨r, h⟩))
      | inr j' =>
        have hm := (hGr j _).mp ⟨r, rfl⟩
        have hm' := (hGr j' _).mp ⟨r', h.symm⟩
        by_contra hne
        have hjj : j ≠ j' := fun e => hne (by rw [e])
        have hd := List.pairwise_iff_getElem.mp hpw
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with hlt | hlt
        · exact disjoint_left.mp (hd j j' j.isLt j'.isLt hlt) hm hm'
        · exact disjoint_left.mp (hd j' j j'.isLt j.isLt hlt) hm' hm
  · constructor
    · rintro ⟨o, r, hr⟩
      cases o with
      | inl i => exact Or.inl ⟨i, r, hr⟩
      | inr j => exact Or.inr ⟨_, List.get_mem _ _, (hGr j y).mp ⟨r, hr⟩⟩
    · rintro (⟨i, r, hr⟩ | ⟨S, hS, hyS⟩)
      · exact ⟨Sum.inl i, r, hr⟩
      · obtain ⟨j, rfl⟩ := List.get_of_mem hS
        obtain ⟨r, hr⟩ := (hGr j y).mpr hyS
        exact ⟨Sum.inr j, r, hr⟩

end Fill'

/-! ### Per-row class counts -/

section RowCounts

variable {m p a y : ℕ}

theorem natCast_eq_iff_mod_lt {p x t : ℕ} (ht : t < p) :
    ((x : ZMod p) = (t : ZMod p)) ↔ x % p = t := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ht]

/-- **L1′ (forward, residue form).** -/
theorem card_fwd_cls (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ m) (hm : Odd m)
    {t : ℕ} (ht : t < p) :
    (p ^ (a - 1) - 1) / 2 ≤ ((fwdLifts m (p ^ a) y).filter (· % p = t)).card ∧
      ((fwdLifts m (p ^ a) y).filter (· % p = t)).card ≤ (p ^ (a - 1) + 1) / 2 := by
  have h : ((fwdLifts m (p ^ a) y).filter (fun x : ℕ => (x : ZMod p) = (t : ZMod p))).card =
      (p ^ (a - 1) - 1) / 2 ∨
      ((fwdLifts m (p ^ a) y).filter (fun x : ℕ => (x : ZMod p) = (t : ZMod p))).card =
      (p ^ (a - 1) + 1) / 2 := L1'_fwd_pow hp hp2 ha hpm hm (t : ZMod p)
  rw [filter_congr fun x _ => natCast_eq_iff_mod_lt ht] at h
  omega

/-- **L1′ (backward, residue form).** -/
theorem card_bwd_cls (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {t : ℕ} (ht : t < p) :
    (p ^ (a - 1) - 1) / 2 ≤ ((bwdLifts m (p ^ a) y).filter (· % p = t)).card ∧
      ((bwdLifts m (p ^ a) y).filter (· % p = t)).card ≤ (p ^ (a - 1) + 1) / 2 := by
  have h : ((bwdLifts m (p ^ a) y).filter (fun x : ℕ => (x : ZMod p) = (t : ZMod p))).card =
      (p ^ (a - 1) - 1) / 2 ∨
      ((bwdLifts m (p ^ a) y).filter (fun x : ℕ => (x : ZMod p) = (t : ZMod p))).card =
      (p ^ (a - 1) + 1) / 2 := L1'_bwd_pow hp hp2 ha hpm hm hy1 hyk (t : ZMod p)
  rw [filter_congr fun x _ => natCast_eq_iff_mod_lt ht] at h
  omega

/-- The class-`t` lifts of a row number between `N - 1` and `N + 1`. -/
theorem card_lifts_cls (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {t : ℕ} (ht : t < p) :
    p ^ (a - 1) - 1 ≤ ((lifts m (p ^ a) y).filter (· % p = t)).card ∧
      ((lifts m (p ^ a) y).filter (· % p = t)).card ≤ p ^ (a - 1) + 1 := by
  have hd := disjoint_fwdLifts_bwdLifts (P := p ^ a) hm hy1 hyk
  rw [lifts_eq_union, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  have h1 := card_fwd_cls (y := y) hp hp2 ha hpm hm ht
  have h2 := card_bwd_cls hp hp2 ha hpm hm hy1 hyk ht
  have hN : Odd (p ^ (a - 1)) := (odd_of_prime hp hp2).pow
  obtain ⟨s, hs⟩ := hN
  rw [hs] at h1 h2 ⊢
  omega

/-- **L1″ (residue form).** At most `2 ⌈(K + 1) / p²⌉` lifts of a row lie in a class modulo
`p²`. -/
theorem card_lifts_cls2 (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : Odd m) (hy1 : 1 ≤ y)
    (hyk : y ≤ (m - 1) / 2) {r : ℕ} (hr : r < p ^ 2) :
    ((lifts m (p ^ a) y).filter (· % (p ^ 2) = r)).card ≤
      2 * (((p ^ a - 1) / 2 + p ^ 2) / p ^ 2) := by
  have h1 := L1''_fwd_pow (a := a) (y := y) hp hpm hm (r : ZMod (p ^ 2))
  have h2 := L1''_bwd_pow (a := a) hp hpm hm hy1 hyk (r : ZMod (p ^ 2))
  rw [filter_congr fun x _ => natCast_eq_iff_mod_lt hr] at h1 h2
  rw [lifts_eq_union, filter_union]
  exact (card_union_le _ _).trans (by omega)

/-- **Orientation lemma.** If `q ∣ m` and `q ∤ 2y`, all lifts of `y` in one class modulo `q`
have the same orientation, so at most `(N + 1)` / 2 of them are in a given class modulo `p`. -/
theorem card_lifts_cls_q (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {q : ℕ} (hqm : q ∣ m) (hqy : ¬ q ∣ 2 * y)
    {t r : ℕ} (ht : t < p) :
    (((lifts m (p ^ a) y).filter (· % p = t)).filter (· % q = r)).card ≤
      (p ^ (a - 1) + 1) / 2 := by
  classical
  have hm' := Nat.odd_iff.mp hm
  by_cases hF : ∃ x ∈ fwdLifts m (p ^ a) y, x % q = r
  · -- every lift in class `r` is forward
    obtain ⟨x, hx, hxr⟩ := hF
    refine (card_le_card fun z hz => ?_).trans (card_fwd_cls (y := y) hp hp2 ha hpm hm ht).2
    obtain ⟨hz1, hzr⟩ := mem_filter.mp hz
    obtain ⟨hzl, hzt⟩ := mem_filter.mp hz1
    refine mem_filter.mpr ⟨?_, hzt⟩
    rcases mem_union.mp ((lifts_eq_union m (p ^ a) y) ▸ hzl) with h | h
    · exact h
    exfalso
    obtain ⟨c, -, rfl⟩ := mem_image.mp hx
    obtain ⟨c', hc', rfl⟩ := mem_image.mp h
    have hc1 := (mem_Icc.mp hc').1
    apply hqy
    have e1 : (y + c * m) % q = y % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hqm]; simp
    have e2 : (c' * m - y + y) % q = 0 := by
      rw [Nat.sub_add_cancel (by have := Nat.mul_le_mul_right m hc1; omega)]
      exact Nat.mod_eq_zero_of_dvd (hqm.mul_left c')
    unfold fwdLift at hxr
    unfold bwdLift at hzr
    rw [e1] at hxr
    have e3 : (y + y) % q = 0 := by
      have e4 : (c' * m - y + y) % q = (y + y) % q := by
        rw [Nat.add_mod, hzr, ← hxr, ← Nat.add_mod]
      rw [← e4]; exact e2
    exact Nat.dvd_of_mod_eq_zero (by rw [two_mul]; exact e3)
  · -- every lift in class `r` is backward
    simp only [not_exists, not_and] at hF
    refine (card_le_card fun z hz => ?_).trans
      (card_bwd_cls hp hp2 ha hpm hm hy1 hyk ht).2
    obtain ⟨hz1, hzr⟩ := mem_filter.mp hz
    obtain ⟨hzl, hzt⟩ := mem_filter.mp hz1
    refine mem_filter.mpr ⟨?_, hzt⟩
    rcases mem_union.mp ((lifts_eq_union m (p ^ a) y) ▸ hzl) with h | h
    · exact absurd hzr (hF z h)
    · exact h

end RowCounts

/-! ### Tiling one class from counts -/

section ClassTiling

/-- **Tiling one class.** If the units `U` exceed `|H| / (p - 1) + p` plus the class bounds
modulo `q` and `p²`, the holes `H` (chunks of `p - 1`, one partial chunk) are tiled by sets of
`p` elements of `H ∪ U` with `q ∤ Σ` and `p² ∤ Σ`. -/
theorem exists_class_tiling {p q : ℕ} (hp : 2 ≤ p) (hq : 0 < q) {H U : Finset ℕ}
    (hdisj : Disjoint H U) {cq cp : ℕ} (hcq : ∀ r, (U.filter (· % q = r)).card ≤ cq)
    (hcp : ∀ r, (U.filter (· % (p ^ 2) = r)).card ≤ cp)
    (hU : H.card / (p - 1) + p + cq + cp ≤ U.card) :
    ∃ L : List (Finset ℕ), L.Pairwise Disjoint ∧
      (∀ S ∈ L, S.card = p ∧ S ⊆ H ∪ U ∧ ¬ q ∣ ∑ x ∈ S, x ∧ ¬ p ^ 2 ∣ ∑ x ∈ S, x) ∧
      ∀ x ∈ H, ∃ S ∈ L, x ∈ S := by
  set j := H.card / (p - 1) with hj
  set r := H.card % (p - 1) with hr
  have hr1 : r < p - 1 := Nat.mod_lt _ (by omega)
  have hHc : H.card = j * (p - 1) + r := by
    rw [hj, hr, mul_comm]; exact (Nat.div_add_mod _ _).symm
  set sizes : List ℕ := List.replicate j (p - 1) ++ (if r = 0 then [] else [r]) with hs
  have hsum : sizes.sum = H.card := by
    rw [hs, List.sum_append, List.sum_replicate, smul_eq_mul, hHc]
    split_ifs with h0 <;> simp [h0]
  have hsz : ∀ s ∈ sizes, s < p := by
    intro s hsm
    rcases List.mem_append.mp hsm with h | h
    · rw [List.eq_of_mem_replicate h]; omega
    · split_ifs at h
      · simp at h
      · rw [List.mem_singleton.mp h]; omega
  have hdem : (sizes.map (p - ·)).sum ≤ j + p := by
    rw [hs, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul, show p - (p - 1) = 1 by omega, mul_one]
    split_ifs <;> simp
  have hU' : j + p + cq + cp ≤ U.card := hU
  exact exists_pTiling hq (by omega) hdisj sizes hsum hsz (by omega) hcq hcp

end ClassTiling

/-! ### Divisibility by `q` through the fold, and the hole rows -/

section Fold

theorem dvd_fold_iff {m q x : ℕ} (hm : 0 < m) (hqm : q ∣ m) :
    q ∣ SquareFree.fold m x ↔ q ∣ x := by
  have h1 : q ∣ x % m ↔ q ∣ x := (Nat.dvd_mod_iff hqm)
  have hlt : x % m ≤ m := (Nat.mod_lt _ hm).le
  have h2 : q ∣ m - x % m ↔ q ∣ x % m := by
    constructor
    · intro h
      have := Nat.dvd_sub hqm h
      rwa [Nat.sub_sub_self hlt] at this
    · intro h; exact Nat.dvd_sub hqm h
  unfold SquareFree.fold
  rcases le_total (x % m) (m - x % m) with h | h
  · rw [min_eq_left h, h1]
  · rw [min_eq_right h, h2, h1]

/-- The hole rows of `T_{q^b}`: `(q ^ (b - 1) - 1) / 2` multiples of `q` in `[1, k]`. -/
theorem card_holeRows {q b : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hb : 1 ≤ b) :
    ((Icc 1 ((q ^ b - 1) / 2)).filter (q ∣ ·)).card = (q ^ (b - 1) - 1) / 2 := by
  have hI : Icc 1 ((q ^ b - 1) / 2) = Ioc 0 ((q ^ b - 1) / 2) := by
    ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
  have hQ : q ^ b = q * q ^ (b - 1) := pow_eq_mul_pow_pred hb
  obtain ⟨s, hs⟩ := (odd_of_prime hq hq2).pow (n := b - 1)
  obtain ⟨t, ht⟩ := odd_of_prime hq hq2
  rw [hQ, hs, ht]
  rw [show (2 * t + 1) * (2 * s + 1) - 1 = 2 * (s * (2 * t + 1) + t) by ring_nf; omega]
  rw [Nat.mul_div_cancel_left _ (by norm_num), show 2 * s + 1 - 1 = 2 * s by omega,
    Nat.mul_div_cancel_left _ (by norm_num)]
  rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ (by omega),
    Nat.div_eq_of_lt (by omega), add_zero]

end Fold

/-! ### The supply condition -/

/-- **The supply inequality.** With `N = p ^ (a - 1)`, `K = (p ^ a - 1) / 2`,
`h_r = (q ^ (b - 1) - 1) / 2` hole rows and `F = (q ^ b - 1) / 2 - h_r - 3` supply rows: the
`F (N - 2)` supply units of a class modulo `p` exceed the demand `|H_t| / (p - 1) + p`
(`|H_t| ≤ h_r (N + 1) + (K + p) / p`) plus the class bounds `F (N + 1) / 2` (modulo `q`) and
`2 F ⌈(K + 1) / p²⌉` (modulo `p²`). -/
def HolesSupply (p q a b : ℕ) : Prop :=
  ((q ^ (b - 1) - 1) / 2 * (p ^ (a - 1) + 1) + ((p ^ a - 1) / 2 + p) / p) / (p - 1) + p +
      ((q ^ b - 1) / 2 - (q ^ (b - 1) - 1) / 2 - 3) * ((p ^ (a - 1) + 1) / 2) +
      ((q ^ b - 1) / 2 - (q ^ (b - 1) - 1) / 2 - 3) * (2 * (((p ^ a - 1) / 2 + p ^ 2) / p ^ 2)) ≤
    ((q ^ b - 1) / 2 - (q ^ (b - 1) - 1) / 2 - 3) * (p ^ (a - 1) - 2)

instance (p q a b : ℕ) : Decidable (HolesSupply p q a b) := by
  unfold HolesSupply; infer_instance

/-! ### Holes and supply of one class after `INTRO(P)` -/

section ClassCounts

variable {n : ℕ} {Hol : ℕ → Prop}

/-- The holes of class `t` modulo `p` left free by `D'`: free multiples of `q`. -/
noncomputable def holesH (D' : PDecomp n Hol) (q p t : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 ((n - 1) / 2)).filter (fun x => q ∣ x ∧ x % p = t ∧ ¬ D'.Uses x)

/-- The supply of class `t` modulo `p`: the free lifts of the supply rows `SR`. -/
noncomputable def supplyU (D' : PDecomp n Hol) (m P p t : ℕ) (SR : Finset ℕ) : Finset ℕ := by
  classical
  exact SR.biUnion (fun y => ((lifts m P y).filter (· % p = t)).filter (fun x => ¬ D'.Uses x))

theorem mem_holesH {D' : PDecomp n Hol} {q p t x : ℕ} :
    x ∈ holesH D' q p t ↔ x ∈ Icc 1 ((n - 1) / 2) ∧ q ∣ x ∧ x % p = t ∧ ¬ D'.Uses x := by
  classical
  unfold holesH
  rw [mem_filter]

theorem mem_supplyU {D' : PDecomp n Hol} {m P p t x : ℕ} {SR : Finset ℕ} :
    x ∈ supplyU D' m P p t SR ↔ ∃ y ∈ SR, x ∈ lifts m P y ∧ x % p = t ∧ ¬ D'.Uses x := by
  classical
  unfold supplyU
  simp only [mem_biUnion, mem_filter, and_assoc]

variable {k p q a : ℕ}

/-- **Hole count.** At most `h_r (N + 1) + (K + p) / p` free holes lie in a class `t` modulo `p`
(`N + 1` per hole row by L1′, plus the multiples `c m`). -/
theorem card_holesH (D' : PDecomp (p ^ a * (2 * k + 1)) Hol) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hpm : ¬ p ∣ 2 * k + 1) (hqm : q ∣ 2 * k + 1) {t : ℕ} (ht : t < p) :
    (holesH D' q p t).card ≤ ((Icc 1 k).filter (q ∣ ·)).card * (p ^ (a - 1) + 1) +
      ((p ^ a - 1) / 2 + p) / p := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hPo : Odd (p ^ a) := (odd_of_prime hp hp2).pow
  have hmk : (2 * k + 1 - 1) / 2 = k := by omega
  set HR := (Icc 1 k).filter (q ∣ ·) with hHR
  set C := (range ((p ^ a - 1) / 2 + 1)).filter
    (fun c => ((0 + c * (2 * k + 1) : ℕ) : ZMod p) = (t : ZMod p)) with hC
  have hsub : holesH D' q p t ⊆
      HR.biUnion (fun y => (lifts (2 * k + 1) (p ^ a) y).filter (· % p = t)) ∪
        C.image (· * (2 * k + 1)) := by
    intro x hx
    obtain ⟨hxI, hqx, hxt, -⟩ := mem_holesH.mp hx
    obtain ⟨hx1, hx2⟩ := mem_Icc.mp hxI
    rcases mem_Icc_cases hPo hm hx1 hx2 with ⟨c, -, hc, rfl⟩ | ⟨-, hy1, hyk, hmem⟩
    · refine mem_union_right _ (mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩,
        rfl⟩)
      rw [zero_add, natCast_eq_iff_mod_lt ht]
      exact hxt
    · rw [hmk] at hyk
      refine mem_union_left _ (mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨mem_Icc.mpr ⟨hy1, hyk⟩,
        (dvd_fold_iff (by omega) hqm).mpr hqx⟩, mem_filter.mpr ⟨hmem, hxt⟩⟩)
  have h1 : (HR.biUnion (fun y => (lifts (2 * k + 1) (p ^ a) y).filter (· % p = t))).card ≤
      HR.card * (p ^ (a - 1) + 1) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ _ fun y hy => ?_).trans (by rw [smul_eq_mul])
    obtain ⟨hyI, -⟩ := mem_filter.mp hy
    obtain ⟨hy1, hyk⟩ := mem_Icc.mp hyI
    exact (card_lifts_cls hp hp2 ha hpm hm hy1 (by omega) ht).2
  have h2 : (C.image (· * (2 * k + 1))).card ≤ ((p ^ a - 1) / 2 + p) / p :=
    card_image_le.trans (card_fwd_cast_le (coprime_of_prime hp hpm) _ 0 _)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))

/-- **Supply counts.** For supply rows `SR` (unit rows of which at most one lift prime to `p` is
used), the supply of class `t ≠ 0` has at least `|SR| (N - 2)` elements, at most
`|SR| (N + 1) / 2` in a class modulo `q`, and at most `2 |SR| ⌈(K + 1) / p²⌉` in a class modulo
`p²`. -/
theorem supplyU_counts (D' : PDecomp (p ^ a * (2 * k + 1)) Hol) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hpm : ¬ p ∣ 2 * k + 1) (hq : q.Prime) (hq2 : q ≠ 2) (hqm : q ∣ 2 * k + 1)
    {SR : Finset ℕ} (hSR : ∀ y ∈ SR, 1 ≤ y ∧ y ≤ k ∧ ¬ q ∣ y)
    (hone : ∀ y ∈ SR, ∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z ∧ ¬ p ∣ z) →
      s ⊆ lifts (2 * k + 1) (p ^ a) y → s.card ≤ 1)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < p) :
    SR.card * (p ^ (a - 1) - 2) ≤ (supplyU D' (2 * k + 1) (p ^ a) p t SR).card ∧
      (∀ r, ((supplyU D' (2 * k + 1) (p ^ a) p t SR).filter (· % q = r)).card ≤
        SR.card * ((p ^ (a - 1) + 1) / 2)) ∧
      (∀ r, ((supplyU D' (2 * k + 1) (p ^ a) p t SR).filter (· % (p ^ 2) = r)).card ≤
        SR.card * (2 * (((p ^ a - 1) / 2 + p ^ 2) / p ^ 2))) := by
  classical
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hmk : (2 * k + 1 - 1) / 2 = k := by omega
  set f : ℕ → Finset ℕ := fun y =>
    ((lifts (2 * k + 1) (p ^ a) y).filter (· % p = t)).filter (fun x => ¬ D'.Uses x) with hf
  have hU : supplyU D' (2 * k + 1) (p ^ a) p t SR = SR.biUnion f := by
    ext x; rw [mem_supplyU, mem_biUnion]; simp only [hf, mem_filter, and_assoc]
  rw [hU]
  have hnp : ∀ x, x % p = t → ¬ p ∣ x := fun x hx h => by
    have := Nat.mod_eq_zero_of_dvd h; omega
  refine ⟨?_, fun r => ?_, fun r => ?_⟩
  · -- lower bound
    have hdis : (SR : Set ℕ).PairwiseDisjoint f := by
      intro y hy y' hy' hne
      obtain ⟨hy1, hyk, -⟩ := hSR y hy
      obtain ⟨hy1', hyk', -⟩ := hSR y' hy'
      exact disjoint_of_subset_left ((filter_subset _ _).trans (filter_subset _ _))
        (disjoint_of_subset_right ((filter_subset _ _).trans (filter_subset _ _))
          (disjoint_lifts hm hy1 (by omega) hy1' (by omega) hne))
    rw [card_biUnion hdis]
    refine (by rw [smul_eq_mul] : SR.card * (p ^ (a - 1) - 2) = SR.card • (p ^ (a - 1) - 2)) ▸
      card_nsmul_le_sum _ _ _ fun y hy => ?_
    obtain ⟨hy1, hyk, -⟩ := hSR y hy
    have hcls := (card_lifts_cls hp hp2 ha hpm hm hy1 (by omega) ht (y := y)).1
    set A := (lifts (2 * k + 1) (p ^ a) y).filter (· % p = t)
    have hused : (A.filter D'.Uses).card ≤ 1 :=
      hone y hy _ (fun z hz => ⟨(mem_filter.mp hz).2,
        hnp z (mem_filter.mp (mem_filter.mp hz).1).2⟩)
        (fun z hz => (mem_filter.mp (mem_filter.mp hz).1).1)
    have hsplit := card_filter_add_card_filter_not (s := A) D'.Uses
    change p ^ (a - 1) - 2 ≤ (A.filter fun x => ¬ D'.Uses x).card
    omega
  · -- class modulo `q`
    rw [filter_biUnion]
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun y hy => ?_).trans
      (by rw [smul_eq_mul]))
    obtain ⟨hy1, hyk, hqy⟩ := hSR y hy
    have hq2y : ¬ q ∣ 2 * y := fun h => ((Nat.Prime.dvd_mul hq).mp h).elim
      (fun h2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)) hqy
    refine (card_le_card fun x hx => ?_).trans
      (card_lifts_cls_q hp hp2 ha hpm hm hy1 (by omega) hqm hq2y ht (r := r))
    obtain ⟨hx1, hxr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx1).1, hxr⟩
  · -- class modulo `p²`
    rw [filter_biUnion]
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun y hy => ?_).trans
      (by rw [smul_eq_mul]))
    obtain ⟨hy1, hyk, -⟩ := hSR y hy
    by_cases hr : r < p ^ 2
    · refine (card_le_card fun x hx => ?_).trans
        (card_lifts_cls2 (a := a) hp hpm hm hy1 (by omega) hr)
      obtain ⟨hx1, hxr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx1).1).1, hxr⟩
    · have : (f y).filter (· % (p ^ 2) = r) = ∅ := filter_false_of_mem fun x _ h => by
        have := Nat.mod_lt x (pow_pos hp.pos 2); omega
      rw [this, card_empty]
      exact Nat.zero_le _

end ClassCounts

end AutoMath.OpenDiscovery.AllOdd
