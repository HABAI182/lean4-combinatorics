import AutoMath.OpenDiscovery.AllOdd.GPairing
import AutoMath.OpenDiscovery.AllOdd.MBlockP

/-!
# `INTRO(P)`: assembling a decomposition of `T_{P m}` for a prime power `P = p ^ e`

Let `m` be odd, `p` an odd prime with `p ∤ m`, `e ≥ 1`, `P = p ^ e`, `K = (P - 1) / 2`. Given a
(possibly hole-bearing) decomposition of `T_m`, `INTRO(P)` produces a decomposition of
`T_{P m}` from

* the **uniform copies**: the forward copies `c ∈ [0, K]` and backward copies `c ∈ [1, K]` of every
  old block whose index is not one of the `N` bad indices of Lemma L1 (good by Lemma L2);
* a family of **`G`-blocks** (in the construction: `g = (N + 1) / 2` conjugated `T3` walks,
  `GPairing.lean`), which absorb the bad copy lifts and the `p`-divisible lifts of unused rows;
* the **M-block** on a spare row `v` (Theorem `M_P`, `MBlockP.lean`).

Partial decompositions (`PDecomp m Hol`) are allowed to leave uncovered the non-units of a
*hole* predicate `Hol`; this covers both complete bases (`Hol = False`, `Decomp m`) and the
hole-bearing prime-power bases `D(Q)^holes`.

## Main results

* `PDecomp`, `PDecomp.ofDecomp`, `PDecomp.toDecomp` — decompositions with holes.
* `exists_introP` — **Theorem 3 (assembly, L2 + L5)**: all blocks (copies, `G`-blocks, M-block)
  are good and pairwise disjoint; every non-unit of `[1, (P m - 1) / 2]` is covered except
  possibly the non-`p`-divisible lifts of hole rows; and the **exact accounting**: a lift of an
  unused row (free row or hole row) is used by the output iff it lies in a `G`-block or in the
  M-block.
* `exists_introP_decomp` — the hole-free case: a `Decomp m` gives a `Decomp (P m)`.
* `introP_lift_free` — every lift of an unused row outside the `G`-blocks and the M-block (in
  particular a reserved anchor pair `(u', fold_n (2 u'))`) is free in the output.
* `mBlock_v_budget` — the M-block uses `K + 1` lifts of `v`, leaving at least `g` forward and
  `g` backward lifts of `v` (for `P ∉ {3, 5, 7, 9}`).
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### Partial decompositions -/

/-- A decomposition of `T_m` with holes, with hole predicate `Hol`: good blocks with pairwise
disjoint arc lengths covering every non-unit arc length of `[1, (m - 1) / 2]` outside `Hol`. -/
structure PDecomp (m : ℕ) (Hol : ℕ → Prop) where
  /-- the index type of the blocks -/
  ι : Type
  /-- the blocks -/
  blk : ι → Block m
  good : ∀ i, (blk i).Good
  cov : ∀ a ∈ Icc 1 ((m - 1) / 2), ¬ Nat.Coprime a m → ¬ Hol a → ∃ i r, (blk i).step r = a
  disj : ∀ i i' r r', (blk i).step r = (blk i').step r' → i = i'

namespace PDecomp

variable {m : ℕ} {Hol : ℕ → Prop}

/-- `y` is an arc length of some block. -/
def Uses (D : PDecomp m Hol) (y : ℕ) : Prop := ∃ i r, (D.blk i).step r = y

/-- A complete decomposition is a decomposition with an empty hole set. -/
def ofDecomp (D : Decomp m) : PDecomp m (fun _ => False) where
  ι := D.ι
  blk := D.blk
  good := D.good
  cov a ha hc _ := D.cov a ha hc
  disj := D.disj

/-- A decomposition with holes whose hole predicate is empty is a complete decomposition. -/
def toDecomp (D : PDecomp m Hol) (h : ∀ a, ¬ Hol a) : Decomp m where
  ι := D.ι
  blk := D.blk
  good := D.good
  cov a ha hc := D.cov a ha hc (h a)
  disj := D.disj

theorem ofDecomp_uses (D : Decomp m) (y : ℕ) : (ofDecomp D).Uses y ↔ D.Uses y := Iff.rfl

theorem toDecomp_uses (D : PDecomp m Hol) (h : ∀ a, ¬ Hol a) (y : ℕ) :
    (D.toDecomp h).Uses y ↔ D.Uses y := Iff.rfl

end PDecomp

/-! ### The blocks of `INTRO(P)` -/

variable {m : ℕ} {Hol : ℕ → Prop}

/-- `κ_B = (∑ step) / d`, the reduced step sum of a block. -/
def kappa (B : Block m) : ℕ := (∑ r, B.step r) / B.d

/-- The good forward copy indices: `c ≤ K` with `p ∤ κ + c m`. -/
abbrev FwdIdx (D : PDecomp m Hol) (P p : ℕ) : Type :=
  {ic : D.ι × ℕ // ic.2 ≤ (P - 1) / 2 ∧ ¬ p ∣ kappa (D.blk ic.1) + ic.2 * m}

/-- The good backward copy indices: `1 ≤ c ≤ K` with `p ∤ c m - κ`. -/
abbrev BwdIdx (D : PDecomp m Hol) (P p : ℕ) : Type :=
  {ic : D.ι × ℕ // 1 ≤ ic.2 ∧ ic.2 ≤ (P - 1) / 2 ∧ ¬ p ∣ ic.2 * m - kappa (D.blk ic.1)}

/-- The blocks of `INTRO(P)`: good forward copies, good backward copies, the `G`-blocks
(`some j`) and the M-block (`none`). -/
noncomputable def introPBlk (D : PDecomp m Hol) (P p : ℕ) {γ : Type} (G : γ → Block (P * m))
    (BM : Block (P * m)) : FwdIdx D P p ⊕ BwdIdx D P p ⊕ Option γ → Block (P * m)
  | Sum.inl a => fwdCopy (D.blk a.1.1) P a.1.2
  | Sum.inr (Sum.inl b) => bwdCopy (D.blk b.1.1) P b.1.2
  | Sum.inr (Sum.inr (some j)) => G j
  | Sum.inr (Sum.inr none) => BM

/-! ### Theorem 3: assembly, goodness, disjointness, coverage and accounting -/

section Assembly

variable {p e : ℕ}

/-- **Theorem 3 (`INTRO(P)` assembly; Lemmas L2 and L5).** Let `D` be a decomposition with holes
of `T_m` with holes `Hol`, `v` an unused row carrying an M-block `BM` (Theorem `M_P`), and `G` a
family of good, pairwise disjoint blocks of `T_{p^e m}`, disjoint from `BM`, such that

* a `G`-block contains a lift of a used row only at a bad copy index (`hGF`, `hGB`),
* every bad copy lift lies in some `G`-block (`hcovF`, `hcovB`),
* every `p`-divisible lift of an unused row (free row or hole row) lies in `G` or in `BM`.

Then the good copies, the `G`-blocks and the M-block form a decomposition with holes of
`T_{p^e m}` whose only possibly uncovered non-units are the non-`p`-divisible lifts of hole rows,
and a lift of an unused row is used iff it lies in a `G`-block or in the M-block. -/
theorem exists_introP (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (D : PDecomp m Hol) {v : ℕ} (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hvU : ¬ D.Uses v)
    {BM : Block (p ^ e * m)} {Sf Sb : Finset ℕ} (hBM : IsMBlock m (p ^ e) v BM Sf Sb)
    {γ : Type} (G : γ → Block (p ^ e * m)) (hG : ∀ j, (G j).Good)
    (hGdisj : ∀ j j' r r', (G j).step r = (G j').step r' → j = j')
    (hGM : ∀ j r r', (G j).step r ≠ BM.step r')
    (hGF : ∀ j r i r' c, (G j).step r = fwdLift m ((D.blk i).step r') c →
      p ∣ kappa (D.blk i) + c * m)
    (hGB : ∀ j r i r' c, 1 ≤ c → (G j).step r = bwdLift m ((D.blk i).step r') c →
      p ∣ c * m - kappa (D.blk i))
    (hcovF : ∀ i r c, c ≤ (p ^ e - 1) / 2 → p ∣ kappa (D.blk i) + c * m →
      ∃ j r', (G j).step r' = fwdLift m ((D.blk i).step r) c)
    (hcovB : ∀ i r c, 1 ≤ c → c ≤ (p ^ e - 1) / 2 → p ∣ c * m - kappa (D.blk i) →
      ∃ j r', (G j).step r' = bwdLift m ((D.blk i).step r) c)
    (hcovA : ∀ y, 1 ≤ y → y ≤ (m - 1) / 2 → ¬ D.Uses y → ∀ z ∈ lifts m (p ^ e) y, p ∣ z →
      (∃ j r, (G j).step r = z) ∨ z ∈ BM.range) :
    ∃ D' : PDecomp (p ^ e * m) (fun z => Hol (SquareFree.fold m z) ∧ ¬ p ∣ z),
      ∀ y, 1 ≤ y → y ≤ (m - 1) / 2 → ¬ D.Uses y → ∀ z ∈ lifts m (p ^ e) y,
        (D'.Uses z ↔ (∃ j r, (G j).step r = z) ∨ z ∈ BM.range) := by
  have hPo : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  have hm' := Nat.odd_iff.mp hm
  have hstep : ∀ (i : D.ι) r, 1 ≤ (D.blk i).step r ∧ (D.blk i).step r ≤ (m - 1) / 2 :=
    fun i r => step_le (D.good i) r
  have hvB : ∀ (i : D.ι) r, (D.blk i).step r ≠ v := fun i r h => hvU ⟨i, r, h⟩
  -- the elements of the M-block fold to `0` or to `v`
  have hfoldM : ∀ z ∈ BM.range, SquareFree.fold m z = 0 ∨ SquareFree.fold m z = v := by
    intro z hz
    rcases (hBM.range_iff z).mp hz with ⟨c, -, -, rfl⟩ | ⟨c, -, rfl⟩ | ⟨c, hc, rfl⟩
    · left
      unfold SquareFree.fold
      rw [Nat.mul_mod_left]
      omega
    · exact Or.inr (fold_fwdLift hm hvk c)
    · exact Or.inr (fold_bwdLift hm hv1 hvk (mem_Icc.mp (hBM.bwd_sub hc)).1)
  have hMstep : ∀ r' {y : ℕ}, 1 ≤ y → y ≤ (m - 1) / 2 → y ≠ v → ∀ {z},
      z ∈ lifts m (p ^ e) y → BM.step r' ≠ z := by
    intro r' y hy1 hyk hyv z hz h
    have hf := fold_of_mem_lifts hm hy1 hyk hz
    rcases hfoldM z ⟨r', h⟩ with h0 | h0 <;> omega
  refine ⟨⟨_, introPBlk D (p ^ e) p G BM, ?_, ?_, ?_⟩, ?_⟩
  · -- every block is good (Lemma L2 for the copies)
    rintro (⟨⟨i, c⟩, hc, hne⟩ | ⟨⟨i, c⟩, hc1, hc, hne⟩ | t)
    · exact (fwdCopyP_good_iff (D.good i) hm hp hp2 he hc).mpr hne
    · exact (bwdCopyP_good_iff (D.good i) hm hp hp2 he hc1 hc).mpr hne
    · rcases t with _ | j
      · exact hBM.good
      · exact hG j
  · -- coverage (Lemma L5)
    intro a ha hcop hH
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
    rcases mem_Icc_cases hPo hm ha1 ha2 with ⟨c, hc1, hc, rfl⟩ | ⟨-, hy1, hyk, hmem⟩
    · obtain ⟨r, hr⟩ := (hBM.range_iff (c * m)).mpr (Or.inl ⟨c, hc1, hc, rfl⟩)
      exact ⟨Sum.inr (Sum.inr none), r, hr⟩
    · by_cases hU : D.Uses (SquareFree.fold m a)
      · obtain ⟨i, r, hr⟩ := hU
        rw [← hr] at hmem
        rcases mem_lifts.mp hmem with ⟨c, hc, hca⟩ | ⟨c, hc1, hc, hca⟩
        · by_cases hbad : p ∣ kappa (D.blk i) + c * m
          · obtain ⟨j, r', hr'⟩ := hcovF i r c hc hbad
            exact ⟨Sum.inr (Sum.inr (some j)), r', hr'.trans hca⟩
          · exact ⟨Sum.inl ⟨(i, c), hc, hbad⟩, r, hca⟩
        · by_cases hbad : p ∣ c * m - kappa (D.blk i)
          · obtain ⟨j, r', hr'⟩ := hcovB i r c hc1 hc hbad
            exact ⟨Sum.inr (Sum.inr (some j)), r', hr'.trans hca⟩
          · refine ⟨Sum.inr (Sum.inl ⟨(i, c), hc1, hc, hbad⟩), (D.blk i).tau r, ?_⟩
            change bwdLift m ((D.blk i).step (tauInv (D.blk i) ((D.blk i).tau r))) c = a
            rw [tauInv_tau (D.good i)]
            exact hca
      · by_cases hpa : p ∣ a
        · rcases hcovA _ hy1 hyk hU a hmem hpa with ⟨j, r, hr⟩ | ⟨r, hr⟩
          · exact ⟨Sum.inr (Sum.inr (some j)), r, hr⟩
          · exact ⟨Sum.inr (Sum.inr none), r, hr⟩
        · exfalso
          have hnH : ¬ Hol (SquareFree.fold m a) := fun h => hH ⟨h, hpa⟩
          have hcopy : Nat.Coprime (SquareFree.fold m a) m := by
            by_contra hc
            obtain ⟨i, r, hr⟩ := D.cov _ (mem_Icc.mpr ⟨hy1, hyk⟩) hc hnH
            exact hU ⟨i, r, hr⟩
          exact hcop ((coprime_mul_of_mem_liftsP hp hm hyk hcopy hmem he).mpr hpa)
  · -- disjointness (Lemma L5)
    rintro (⟨⟨i, c⟩, hc, hne⟩ | ⟨⟨i, c⟩, hc1, hc, hne⟩ | t)
      (⟨⟨i', c'⟩, hc', hne'⟩ | ⟨⟨i', c'⟩, hc1', hc', hne'⟩ | t') r r' h
    · obtain ⟨h1, h2⟩ := fwdCopy_step_inj (D.good i) (D.good i') hm h
      have := D.disj _ _ _ _ h1
      subst this h2
      rfl
    · exact absurd h (fwdCopy_step_ne_bwdCopy_step (D.good i) (D.good i') hm hc1' r r')
    · exfalso
      rcases t' with _ | j
      · have h' : BM.step r' = fwdLift m ((D.blk i).step r) c := h.symm
        exact hMstep r' (hstep i r).1 (hstep i r).2 (hvB i r)
          (mem_lifts.mpr (Or.inl ⟨c, hc, rfl⟩)) h'
      · have h' : (G j).step r' = fwdLift m ((D.blk i).step r) c := h.symm
        exact hne (hGF j r' i r c h')
    · exact absurd h.symm (fwdCopy_step_ne_bwdCopy_step (D.good i') (D.good i) hm hc1 r' r)
    · obtain ⟨h1, h2⟩ := bwdCopy_step_inj (D.good i) (D.good i') hm hc1 hc1' h
      have := D.disj _ _ _ _ h1
      subst this h2
      rfl
    · exfalso
      have hs := hstep i (tauInv (D.blk i) r)
      rcases t' with _ | j
      · have h' : BM.step r' = bwdLift m ((D.blk i).step (tauInv (D.blk i) r)) c := h.symm
        exact hMstep r' hs.1 hs.2 (hvB i _) (mem_lifts.mpr (Or.inr ⟨c, hc1, hc, rfl⟩)) h'
      · have h' : (G j).step r' = bwdLift m ((D.blk i).step (tauInv (D.blk i) r)) c := h.symm
        exact hne (hGB j r' i _ c hc1 h')
    · exfalso
      rcases t with _ | j
      · have h' : BM.step r = fwdLift m ((D.blk i').step r') c' := h
        exact hMstep r (hstep i' r').1 (hstep i' r').2 (hvB i' r')
          (mem_lifts.mpr (Or.inl ⟨c', hc', rfl⟩)) h'
      · have h' : (G j).step r = fwdLift m ((D.blk i').step r') c' := h
        exact hne' (hGF j r i' r' c' h')
    · exfalso
      have hs := hstep i' (tauInv (D.blk i') r')
      rcases t with _ | j
      · have h' : BM.step r = bwdLift m ((D.blk i').step (tauInv (D.blk i') r')) c' := h
        exact hMstep r hs.1 hs.2 (hvB i' _) (mem_lifts.mpr (Or.inr ⟨c', hc1', hc', rfl⟩)) h'
      · have h' : (G j).step r = bwdLift m ((D.blk i').step (tauInv (D.blk i') r')) c' := h
        exact hne' (hGB j r i' _ c' hc1' h')
    · rcases t with _ | j <;> rcases t' with _ | j'
      · rfl
      · have h' : BM.step r = (G j').step r' := h
        exact absurd h'.symm (hGM j' r' r)
      · have h' : (G j).step r = BM.step r' := h
        exact absurd h' (hGM j r r')
      · have h' : (G j).step r = (G j').step r' := h
        rw [hGdisj j j' r r' h']
  · -- exact accounting of the lifts of the unused rows
    intro y hy1 hyk hyU z hz
    have hfz := fold_of_mem_lifts hm hy1 hyk hz
    constructor
    · rintro ⟨⟨⟨i, c⟩, hc, hne⟩ | ⟨⟨i, c⟩, hc1, hc, hne⟩ | t, r, hr⟩
      · exfalso
        have hr' : fwdLift m ((D.blk i).step r) c = z := hr
        refine hyU ⟨i, r, ?_⟩
        rw [← hfz, ← hr']
        exact (fold_fwdLift hm (hstep i r).2 c).symm
      · exfalso
        have hr' : bwdLift m ((D.blk i).step (tauInv (D.blk i) r)) c = z := hr
        have hs := hstep i (tauInv (D.blk i) r)
        refine hyU ⟨i, tauInv (D.blk i) r, ?_⟩
        rw [← hfz, ← hr']
        exact (fold_bwdLift hm hs.1 hs.2 hc1).symm
      · rcases t with _ | j
        · exact Or.inr ⟨r, hr⟩
        · exact Or.inl ⟨j, r, hr⟩
    · rintro (⟨j, r, hr⟩ | ⟨r, hr⟩)
      · exact ⟨Sum.inr (Sum.inr (some j)), r, hr⟩
      · exact ⟨Sum.inr (Sum.inr none), r, hr⟩

/-- **Theorem 3, hole-free case.** From a complete decomposition `D(m)`, `INTRO(P)` produces a
complete decomposition `D(P m)`; a lift of a free row is used iff it lies in a `G`-block or in
the M-block. -/
theorem exists_introP_decomp (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (D : Decomp m) {v : ℕ} (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hvU : ¬ D.Uses v)
    {BM : Block (p ^ e * m)} {Sf Sb : Finset ℕ} (hBM : IsMBlock m (p ^ e) v BM Sf Sb)
    {γ : Type} (G : γ → Block (p ^ e * m)) (hG : ∀ j, (G j).Good)
    (hGdisj : ∀ j j' r r', (G j).step r = (G j').step r' → j = j')
    (hGM : ∀ j r r', (G j).step r ≠ BM.step r')
    (hGF : ∀ j r i r' c, (G j).step r = fwdLift m ((D.blk i).step r') c →
      p ∣ kappa (D.blk i) + c * m)
    (hGB : ∀ j r i r' c, 1 ≤ c → (G j).step r = bwdLift m ((D.blk i).step r') c →
      p ∣ c * m - kappa (D.blk i))
    (hcovF : ∀ i r c, c ≤ (p ^ e - 1) / 2 → p ∣ kappa (D.blk i) + c * m →
      ∃ j r', (G j).step r' = fwdLift m ((D.blk i).step r) c)
    (hcovB : ∀ i r c, 1 ≤ c → c ≤ (p ^ e - 1) / 2 → p ∣ c * m - kappa (D.blk i) →
      ∃ j r', (G j).step r' = bwdLift m ((D.blk i).step r) c)
    (hcovA : ∀ y, 1 ≤ y → y ≤ (m - 1) / 2 → ¬ D.Uses y → ∀ z ∈ lifts m (p ^ e) y, p ∣ z →
      (∃ j r, (G j).step r = z) ∨ z ∈ BM.range) :
    ∃ D' : Decomp (p ^ e * m),
      ∀ y, 1 ≤ y → y ≤ (m - 1) / 2 → ¬ D.Uses y → ∀ z ∈ lifts m (p ^ e) y,
        (D'.Uses z ↔ (∃ j r, (G j).step r = z) ∨ z ∈ BM.range) := by
  obtain ⟨D', hD'⟩ := exists_introP hm hp hp2 he (PDecomp.ofDecomp D) hv1 hvk hvU hBM G hG
    hGdisj hGM hGF hGB hcovF hcovB hcovA
  exact ⟨D'.toDecomp fun _ h => h.1, hD'⟩

/-- **Free lifts after `INTRO(P)`.** In the output of `exists_introP`, every lift of an unused
row that lies neither in a `G`-block nor in the M-block is free; in particular a reserved anchor
pair `(u', fold_n (2 u'))` kept out of the `G`-blocks and the M-block stays free. -/
theorem introP_lift_free {n : ℕ} {Hol' : ℕ → Prop} (D' : PDecomp n Hol') {γ : Type}
    {G : γ → Block n} {BM : Block n} {z : ℕ}
    (hacc : D'.Uses z ↔ (∃ j r, (G j).step r = z) ∨ z ∈ BM.range)
    (hG : ∀ j r, (G j).step r ≠ z) (hM : z ∉ BM.range) : ¬ D'.Uses z := fun h =>
  (hacc.mp h).elim (fun ⟨j, r, hr⟩ => hG j r hr) hM

end Assembly

/-! ### The lifts of the spare row `v` -/

/-- **Row `v` accounting (L3).** The M-block uses exactly `K + 1` lifts of `v` (`|Sf| + |Sb|`);
for `P = p ^ e ∉ {3, 5, 7, 9}` at least `g = (N + 1) / 2` forward and `g` backward lifts of `v`
remain for the `G`-blocks. -/
theorem mBlock_v_budget {p e v : ℕ} {BM : Block (p ^ e * m)} {Sf Sb : Finset ℕ}
    (hBM : IsMBlock m (p ^ e) v BM Sf Sb) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (h3 : p ^ e ≠ 3) (h5 : p ^ e ≠ 5) (h7 : p ^ e ≠ 7) (h9 : p ^ e ≠ 9) :
    Sf.card + Sb.card = (p ^ e - 1) / 2 + 1 ∧
      (p ^ (e - 1) + 1) / 2 ≤ (p ^ e - 1) / 2 + 1 - Sf.card ∧
      (p ^ (e - 1) + 1) / 2 ≤ (p ^ e - 1) / 2 - Sb.card :=
  ⟨hBM.card_add, L3_row_v (L3_K_ge hp hp2 he h3 h5 h7 h9) (IsMBlock.card_fwd_le hBM)
    (IsMBlock.card_bwd_le hBM)⟩

end AutoMath.OpenDiscovery.AllOdd
