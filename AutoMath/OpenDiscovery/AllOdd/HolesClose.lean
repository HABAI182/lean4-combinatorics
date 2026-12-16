import AutoMath.OpenDiscovery.AllOdd.Dispatch

/-!
# Two prime powers, both exponents `≥ 2`: closing `D(Q)^holes` followed by `INTRO(P)`

Let `Q = q ^ b < P = p ^ a` (`p ≠ q` odd primes, `a, b ≥ 2`), `n = P Q`, `N = p ^ (a - 1)`,
`M = q ^ (b - 1)`. We run `INTRO(P)` on the base `D(Q)^holes` (`introP_unconditional`, anchor
`(1, 2)`, spare `v = 3`, or `v = 4` when `q = 3`) and fill the remaining holes class by class
modulo `p` with constant-residue `p`-blocks.

The fillers of a class `t` are all free units of the class except four reserved values (the
anchor pair `1, 2` and two consecutive spares on row `1`). The hole lifts of the class are cut
into chunks of `p - 1` (one filler each, where `q ∤ Σ` is automatic) and one partial chunk, whose
fillers are taken from the units `≡ 1` and `≡ -1 (mod q)` in suitable numbers (the two-residue
fill). The class bounds modulo `p²` are counted by the Chinese remainder theorem.

## Main results

* `exists_two_residue_fill` — the partial chunk.
* `exists_class_tiling_two` — tiling one class.
* `holes_numeric` — the supply inequalities for every pair outside `EXC_H`.
* `pbase_holes` — **`Inv_P(p ^ a q ^ b)` with prime-power spare-safety, outside `EXC_H`.**
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### Fills -/

section Fills

/-- Elements of `[0, L]` in one class modulo `d` number at most `L / d + 1`. -/
theorem card_le_of_mod_eq {S : Finset ℕ} {d L r : ℕ}
    (hS : ∀ x ∈ S, x ≤ L ∧ x % d = r) : S.card ≤ L / d + 1 := by
  have hinj : Set.InjOn (· / d) (S : Set ℕ) := by
    intro x hx y hy h
    have hx2 := (hS x (mem_coe.mp hx)).2
    have hy2 := (hS y (mem_coe.mp hy)).2
    have h' : x / d = y / d := h
    calc x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
      _ = d * (y / d) + y % d := by rw [h', hx2, hy2]
      _ = y := Nat.div_add_mod y d
  have := card_le_card_of_injOn (· / d) (t := range (L / d + 1)) (fun x hx => mem_coe.mpr
    (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS x (mem_coe.mp hx)).1)))) hinj
  rwa [card_range] at this

/-- Congruent sums have the same divisibility. -/
theorem dvd_iff_of_mod_eq {a b q : ℕ} (h : a % q = b % q) : q ∣ a ↔ q ∣ b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h]

/-- The sum of a set of integers all `≡ ρ (mod q)` is `≡ |S| ρ`. -/
theorem sum_mod_of_const {q ρ : ℕ} {S : Finset ℕ} (h : ∀ x ∈ S, x % q = ρ % q) :
    (∑ x ∈ S, x) % q = (S.card * ρ) % q := by
  have : ∑ x ∈ S, x ≡ ∑ _x ∈ S, ρ [MOD q] := sum_modEq_sum fun x hx => h x hx
  rwa [sum_const, smul_eq_mul] at this

/-- **One filler.** If at most `c` elements of `W` share a class modulo `p²` and `|W| > c`, some
`x ∈ W` has `p² ∤ σ + x`. -/
theorem exists_one_fill {p c σ : ℕ} {W : Finset ℕ} (hp : 0 < p) (hW : c + 1 ≤ W.card)
    (hc : ∀ r, (W.filter (· % (p ^ 2) = r)).card ≤ c) : ∃ x ∈ W, ¬ p ^ 2 ∣ σ + x := by
  classical
  by_contra hno
  have hsub : W ⊆ W.filter (· % (p ^ 2) = (p ^ 2 - σ % p ^ 2) % p ^ 2) := fun x hx =>
    mem_filter.mpr ⟨hx, mod_eq_of_dvd_add (pow_pos hp 2) (by
      by_contra h
      exact hno ⟨x, hx, h⟩)⟩
  have := (card_le_card hsub).trans (hc _)
  omega

/-- The two-residue fill, with the last filler taken from `A`. -/
theorem exists_two_residue_fill_left {p q c need σ ρ₁ ρ₂ : ℕ} (hp : 0 < p)
    {A B : Finset ℕ} (hAB : Disjoint A B) (hA : ∀ x ∈ A, x % q = ρ₁ % q)
    (hB : ∀ x ∈ B, x % q = ρ₂ % q) (hρ : ρ₁ % q ≠ ρ₂ % q)
    (hcA : ∀ r, (A.filter (· % (p ^ 2) = r)).card ≤ c)
    (hneed : 2 ≤ need) (hB1 : 1 ≤ B.card) (hsum : need + 1 + c ≤ A.card + B.card)
    (hA2 : c + 2 ≤ A.card) :
    ∃ V ⊆ A ∪ B, V.card = need ∧ ¬ q ∣ σ + ∑ x ∈ V, x ∧ ¬ p ^ 2 ∣ σ + ∑ x ∈ V, x := by
  classical
  set y₀ := min B.card (need - 1) with hy₀
  -- the number `y` of fillers from `B`
  obtain ⟨y, hyy, hyy', hyq⟩ : ∃ y, y ≤ y₀ ∧ y₀ ≤ y + 1 ∧
      ¬ q ∣ σ + (need - y) * ρ₁ + y * ρ₂ := by
    by_contra hno
    have h0 : q ∣ σ + (need - y₀) * ρ₁ + y₀ * ρ₂ := by
      by_contra h; exact hno ⟨y₀, le_rfl, by omega, h⟩
    have h1 : q ∣ σ + (need - (y₀ - 1)) * ρ₁ + (y₀ - 1) * ρ₂ := by
      by_contra h; exact hno ⟨y₀ - 1, by omega, by omega, h⟩
    obtain ⟨z, hz⟩ : ∃ z, y₀ = z + 1 := ⟨y₀ - 1, by omega⟩
    rw [hz, show z + 1 - 1 = z by omega] at h1
    rw [hz] at h0
    set S := σ + (need - (z + 1)) * ρ₁ + z * ρ₂
    have e0 : σ + (need - (z + 1)) * ρ₁ + (z + 1) * ρ₂ = S + ρ₂ := by ring
    have e1 : σ + (need - z) * ρ₁ + z * ρ₂ = S + ρ₁ := by
      rw [show need - z = (need - (z + 1)) + 1 by omega]
      ring
    rw [e0] at h0
    rw [e1] at h1
    have h2 : (S + ρ₁) % q = (S + ρ₂) % q := by
      rw [Nat.dvd_iff_mod_eq_zero.mp h0, Nat.dvd_iff_mod_eq_zero.mp h1]
    exact hρ (Nat.ModEq.add_left_cancel' S h2)
  set x := need - y with hx
  have hx1 : 1 ≤ x := by omega
  have hxA : x + c ≤ A.card := by omega
  obtain ⟨Vb, hVbB, hVbc⟩ := exists_subset_card_eq (show y ≤ B.card by omega)
  obtain ⟨Va, hVaA, hVac⟩ := exists_subset_card_eq (show x - 1 ≤ A.card by omega)
  have hA' : c + 1 ≤ (A \ Va).card := by rw [card_sdiff_of_subset hVaA]; omega
  obtain ⟨z, hz, hzp⟩ := exists_one_fill (σ := σ + ∑ w ∈ Va, w + ∑ w ∈ Vb, w) hp hA'
    (fun r => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hcA r))
  obtain ⟨hzA, hzVa⟩ := mem_sdiff.mp hz
  have hzVb : z ∉ Vb := fun h => disjoint_left.mp hAB hzA (hVbB h)
  have hVab : Disjoint Va Vb := disjoint_of_subset_left hVaA (disjoint_of_subset_right hVbB hAB)
  have hzU : z ∉ Va ∪ Vb := fun h => (mem_union.mp h).elim hzVa hzVb
  refine ⟨insert z (Va ∪ Vb), insert_subset (mem_union_left _ hzA)
    (union_subset_union hVaA hVbB), ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hzU, card_union_of_disjoint hVab]
    omega
  · rw [sum_insert hzU, sum_union hVab]
    intro hd
    apply hyq
    have ha := sum_mod_of_const (S := Va) fun w hw => hA w (hVaA hw)
    have hb := sum_mod_of_const (S := Vb) fun w hw => hB w (hVbB hw)
    have hz' := hA z hzA
    rw [hVac] at ha
    rw [hVbc] at hb
    refine (dvd_iff_of_mod_eq ?_).mp hd
    have e : σ + (need - y) * ρ₁ + y * ρ₂ = σ + ρ₁ + (x - 1) * ρ₁ + y * ρ₂ := by
      rw [show need - y = (x - 1) + 1 by omega]
      ring
    rw [e]
    have e2 : σ + (z + (∑ w ∈ Va, w + ∑ w ∈ Vb, w)) = σ + z + ∑ w ∈ Va, w + ∑ w ∈ Vb, w := by
      ring
    rw [e2]
    exact Nat.ModEq.add (Nat.ModEq.add (Nat.ModEq.add_left σ hz') ha) hb
  · rw [sum_insert hzU, sum_union hVab]
    have e2 : σ + (z + (∑ w ∈ Va, w + ∑ w ∈ Vb, w)) = σ + ∑ w ∈ Va, w + ∑ w ∈ Vb, w + z := by
      ring
    rw [e2]
    exact hzp

/-- **The two-residue fill (partial chunk).** Let `A`, `B` be disjoint pools in two distinct
classes modulo `q`, each with at most `c` elements in a class modulo `p²`. If both are nonempty
and `|A| + |B| ≥ max(need + 1 + c, 2c + 3)`, then for every `σ` some `need`-subset `V` of
`A ∪ B` has `q ∤ σ + Σ V` and `p² ∤ σ + Σ V`. -/
theorem exists_two_residue_fill {p q c need σ ρ₁ ρ₂ : ℕ} (hp : 0 < p)
    {A B : Finset ℕ} (hAB : Disjoint A B) (hA : ∀ x ∈ A, x % q = ρ₁ % q)
    (hB : ∀ x ∈ B, x % q = ρ₂ % q) (hρ : ρ₁ % q ≠ ρ₂ % q)
    (hcA : ∀ r, (A.filter (· % (p ^ 2) = r)).card ≤ c)
    (hcB : ∀ r, (B.filter (· % (p ^ 2) = r)).card ≤ c)
    (hneed : 2 ≤ need) (hA1 : 1 ≤ A.card) (hB1 : 1 ≤ B.card)
    (hsum : need + 1 + c ≤ A.card + B.card) (hsum2 : 2 * c + 3 ≤ A.card + B.card) :
    ∃ V ⊆ A ∪ B, V.card = need ∧ ¬ q ∣ σ + ∑ x ∈ V, x ∧ ¬ p ^ 2 ∣ σ + ∑ x ∈ V, x := by
  rcases (show c + 2 ≤ A.card ∨ c + 2 ≤ B.card by omega) with h | h
  · exact exists_two_residue_fill_left hp hAB hA hB hρ hcA hneed hB1 hsum h
  · obtain ⟨V, hV, h1, h2, h3⟩ := exists_two_residue_fill_left (σ := σ) hp hAB.symm hB hA
      (Ne.symm hρ) hcB hneed hA1 (by omega) h
    exact ⟨V, hV.trans (union_comm B A).le, h1, h2, h3⟩

/-- Full chunks: `j` chunks of `p - 1` hole lifts (multiples of `q`), one unit filler each. -/
theorem exists_full_tiling {p q cW : ℕ} (hp : 2 ≤ p) {H₀ U : Finset ℕ}
    (hHq : ∀ x ∈ H₀, q ∣ x) (hUq : ∀ x ∈ U, ¬ q ∣ x)
    (hcW : ∀ r, (U.filter (· % (p ^ 2) = r)).card ≤ cW) {H W : Finset ℕ} (hH : H ⊆ H₀)
    (hW : W ⊆ U) (j : ℕ) (hHc : H.card = j * (p - 1)) (hWc : j + cW ≤ W.card) :
    ∃ L : List (Finset ℕ), L.Pairwise Disjoint ∧
      (∀ S ∈ L, S.card = p ∧ S ⊆ H ∪ W ∧ ¬ q ∣ ∑ x ∈ S, x ∧ ¬ p ^ 2 ∣ ∑ x ∈ S, x) ∧
      ∀ x ∈ H, ∃ S ∈ L, x ∈ S := by
  classical
  have hdisj : Disjoint H₀ U := disjoint_left.mpr fun x hx hxU => hUq x hxU (hHq x hx)
  refine exists_tiling (d := p) (E := cW) (fun S => ¬ q ∣ ∑ x ∈ S, x ∧ ¬ p ^ 2 ∣ ∑ x ∈ S, x)
    hdisj (List.replicate j (p - 1)) H W hH hW
    (by rw [List.sum_replicate, smul_eq_mul, hHc]) (fun s hs => by
      rw [List.eq_of_mem_replicate hs]; omega)
    (by rw [List.map_replicate, List.sum_replicate, smul_eq_mul,
      show p - (p - 1) = 1 by omega, mul_one]; exact hWc) ?_
  intro s hs C hC hCc W' hW' hW'c
  rw [List.eq_of_mem_replicate hs] at hCc hW'c ⊢
  obtain ⟨x, hxW, hxp⟩ := exists_one_fill (σ := ∑ y ∈ C, y) (by omega) (by omega)
    (fun r => (card_le_card (filter_subset_filter _ hW')).trans (hcW r))
  have hxC : x ∉ C := fun h => hUq x (hW' hxW) (hHq x (hC h))
  refine ⟨{x}, singleton_subset_iff.mpr hxW, by rw [card_singleton]; omega, ?_, ?_⟩
  · rw [union_comm, ← insert_eq, sum_insert hxC]
    intro hd
    exact hUq x (hW' hxW) ((Nat.dvd_add_left (dvd_sum fun y hy => hHq y (hC hy))).mp hd)
  · rw [union_comm, ← insert_eq, sum_insert hxC, add_comm]
    exact hxp

/-- **Tiling one class modulo `p`.** The hole lifts `H` (multiples of `q`) are covered by
pairwise disjoint sets of `p` elements of `H ∪ W` with `q ∤ Σ` and `p² ∤ Σ`. -/
theorem exists_class_tiling_two {p q c cW : ℕ} (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    {H W : Finset ℕ} (hHq : ∀ x ∈ H, q ∣ x) (hWq : ∀ x ∈ W, ¬ q ∣ x)
    (hcW : ∀ r, (W.filter (· % (p ^ 2) = r)).card ≤ cW)
    (hW : p - 1 + H.card / (p - 1) + cW ≤ W.card)
    {A B : Finset ℕ} (hAW : A ⊆ W) (hBW : B ⊆ W)
    (hA : ∀ x ∈ A, x % q = 1) (hB : ∀ x ∈ B, x % q = q - 1)
    (hcA : ∀ r, (A.filter (· % (p ^ 2) = r)).card ≤ c)
    (hcB : ∀ r, (B.filter (· % (p ^ 2) = r)).card ≤ c)
    (hA1 : 1 ≤ A.card) (hB1 : 1 ≤ B.card) (h1 : p + c ≤ A.card + B.card)
    (h2 : 2 * c + 3 ≤ A.card + B.card) :
    ∃ L : List (Finset ℕ), L.Pairwise Disjoint ∧
      (∀ S ∈ L, S.card = p ∧ S ⊆ H ∪ W ∧ ¬ q ∣ ∑ x ∈ S, x ∧ ¬ p ^ 2 ∣ ∑ x ∈ S, x) ∧
      ∀ x ∈ H, ∃ S ∈ L, x ∈ S := by
  classical
  set j := H.card / (p - 1) with hj
  set r := H.card % (p - 1) with hr
  have hr1 : r < p - 1 := Nat.mod_lt _ (by omega)
  have hHc : H.card = j * (p - 1) + r := by
    rw [hj, hr, mul_comm]; exact (Nat.div_add_mod _ _).symm
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · exact exists_full_tiling (by omega) hHq hWq hcW subset_rfl subset_rfl j (by omega)
      (by omega)
  -- the partial chunk
  have hAB : Disjoint A B := disjoint_left.mpr fun x hxA hxB => by
    have := hA x hxA; have := hB x hxB; omega
  obtain ⟨C₀, hC₀H, hC₀c⟩ := exists_subset_card_eq (show r ≤ H.card by omega)
  have hq1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have hq2 : (q - 1) % q = q - 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨V₀, hV₀, hV₀c, hV₀q, hV₀p⟩ := exists_two_residue_fill (σ := ∑ x ∈ C₀, x)
    (p := p) (q := q) (c := c) (need := p - r) (ρ₁ := 1) (ρ₂ := q - 1) (by omega) hAB
    (fun x hx => by rw [hq1]; exact hA x hx) (fun x hx => by rw [hq2]; exact hB x hx)
    (by rw [hq1, hq2]; omega) hcA hcB (by omega) hA1 hB1 (by omega) h2
  have hV₀W : V₀ ⊆ W := hV₀.trans (union_subset hAW hBW)
  have hdisj : Disjoint H W := disjoint_left.mpr fun x hx hxW => hWq x hxW (hHq x hx)
  have hCV : Disjoint C₀ V₀ := disjoint_of_subset_left hC₀H (disjoint_of_subset_right hV₀W hdisj)
  obtain ⟨L, hLp, hLS, hLc⟩ := exists_full_tiling (by omega) hHq hWq hcW
    (H := H \ C₀) (W := W \ V₀) sdiff_subset sdiff_subset j
    (by rw [card_sdiff_of_subset hC₀H]; omega)
    (by rw [card_sdiff_of_subset hV₀W]; omega)
  refine ⟨(C₀ ∪ V₀) :: L, List.pairwise_cons.mpr ⟨fun S hS => ?_, hLp⟩, ?_, ?_⟩
  · refine disjoint_of_subset_right (hLS S hS).2.1 ?_
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨disjoint_sdiff, disjoint_of_subset_left hC₀H
        (disjoint_of_subset_right sdiff_subset hdisj)⟩,
      ⟨disjoint_of_subset_right sdiff_subset
        (disjoint_of_subset_left hV₀W hdisj.symm), disjoint_sdiff⟩⟩
  · intro S hS
    rcases List.mem_cons.mp hS with rfl | hS
    · refine ⟨by rw [card_union_of_disjoint hCV]; omega, union_subset_union hC₀H hV₀W, ?_, ?_⟩
      · rw [sum_union hCV]; exact hV₀q
      · rw [sum_union hCV]; exact hV₀p
    · obtain ⟨e1, e2, e3⟩ := hLS S hS
      exact ⟨e1, e2.trans (union_subset_union sdiff_subset sdiff_subset), e3⟩
  · intro x hx
    by_cases hxC : x ∈ C₀
    · exact ⟨C₀ ∪ V₀, List.mem_cons_self, mem_union_left _ hxC⟩
    · obtain ⟨S, hS, hxS⟩ := hLc x (mem_sdiff.mpr ⟨hx, hxC⟩)
      exact ⟨S, List.mem_cons_of_mem _ hS, hxS⟩

end Fills

/-! ### Numeric supply inequalities -/

section Numeric

/-- The supply inequalities, in terms of `N = p ^ (a - 1)` and `M = q ^ (b - 1)`. -/
def HolesCond (p q N M : ℕ) : Prop :=
  11 ≤ N ∧
  p + ((p * N * (q * M) - 1) / 2 / (q * p ^ 2) + 1) + ((N + 1) / 2 + 4) ≤ (M - 1) * (N - 2) ∧
  2 * ((p * N * (q * M) - 1) / 2 / (q * p ^ 2) + 1) + 3 + ((N + 1) / 2 + 4) ≤
    (M - 1) * (N - 2) ∧
  p - 1 + ((M - 1) / 2 * (N + 1) + ((p * N - 1) / 2 + p) / p) / (p - 1) +
      ((p * N * (q * M) - 1) / 2 / p ^ 2 + 1) + ((N + 1) / 2 + 4) ≤
    ((q * M - 1) / 2 - (M - 1) / 2 - 1) * (N - 2)

instance (p q N M : ℕ) : Decidable (HolesCond p q N M) := by
  unfold HolesCond; infer_instance

/-- The floor bounds behind `HolesCond`. -/
theorem holesCond_bounds {p q N M : ℕ} (hp : 3 ≤ p) (hq : Odd q) (hN : Odd N) (hM : Odd M) :
    2 * p * ((p * N * (q * M) - 1) / 2 / (q * p ^ 2)) ≤ N * M ∧
    2 * p * ((p * N * (q * M) - 1) / 2 / p ^ 2) ≤ q * M * N ∧
    2 * ((M - 1) / 2 * (N + 1) + ((p * N - 1) / 2 + p) / p) ≤ M * (N + 1) ∧
    2 * ((N + 1) / 2) = N + 1 ∧
    2 * ((q * M - 1) / 2 - (M - 1) / 2) = (q - 1) * M := by
  obtain ⟨n, rfl⟩ := hN
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨r, rfl⟩ := hq
  set L := (p * (2 * n + 1) * ((2 * r + 1) * (2 * m + 1)) - 1) / 2 with hL
  have hL2 : 2 * L ≤ p * (2 * n + 1) * ((2 * r + 1) * (2 * m + 1)) := by omega
  have hqp : 0 < (2 * r + 1) * p := Nat.mul_pos (by omega) (by omega)
  refine ⟨?_, ?_, ?_, by omega, ?_⟩
  · refine Nat.le_of_mul_le_mul_left ?_ hqp
    have := Nat.div_mul_le_self L ((2 * r + 1) * p ^ 2)
    calc (2 * r + 1) * p * (2 * p * (L / ((2 * r + 1) * p ^ 2)))
        = 2 * (L / ((2 * r + 1) * p ^ 2) * ((2 * r + 1) * p ^ 2)) := by ring
      _ ≤ 2 * L := by omega
      _ ≤ p * (2 * n + 1) * ((2 * r + 1) * (2 * m + 1)) := hL2
      _ = (2 * r + 1) * p * ((2 * n + 1) * (2 * m + 1)) := by ring
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < p by omega)
    have := Nat.div_mul_le_self L (p ^ 2)
    calc p * (2 * p * (L / p ^ 2)) = 2 * (L / p ^ 2 * p ^ 2) := by ring
      _ ≤ 2 * L := by omega
      _ ≤ p * (2 * n + 1) * ((2 * r + 1) * (2 * m + 1)) := hL2
      _ = p * ((2 * r + 1) * (2 * m + 1) * (2 * n + 1)) := by ring
  · have hZ := Nat.div_mul_le_self ((p * (2 * n + 1) - 1) / 2 + p) p
    have hK : 2 * ((p * (2 * n + 1) - 1) / 2) < p * (2 * n + 1) := by
      have : 1 ≤ p * (2 * n + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    have h2Z : 2 * (((p * (2 * n + 1) - 1) / 2 + p) / p) ≤ 2 * n + 2 := by
      by_contra hc
      have h3 : (2 * n + 3) * p ≤ 2 * (((p * (2 * n + 1) - 1) / 2 + p) / p) * p :=
        Nat.mul_le_mul_right p (by omega)
      have h4 : 2 * (((p * (2 * n + 1) - 1) / 2 + p) / p) * p ≤
          2 * ((p * (2 * n + 1) - 1) / 2) + 2 * p := by
        rw [Nat.mul_assoc, ← Nat.mul_add]; exact Nat.mul_le_mul_left 2 hZ
      have e : p * (2 * n + 1) = (2 * n + 1) * p := Nat.mul_comm _ _
      have e2 : (2 * n + 3) * p = (2 * n + 1) * p + 2 * p := by ring
      rw [e2] at h3
      rw [e] at hK
      omega
    rw [show (2 * m + 1 - 1) / 2 = m by omega]
    nlinarith
  · have h1 : ((2 * r + 1) * (2 * m + 1) - 1) / 2 = 2 * r * m + r + m := by
      have : (2 * r + 1) * (2 * m + 1) - 1 = 2 * (2 * r * m + r + m) := by ring_nf; omega
      omega
    have h2 : (2 * m + 1 - 1) / 2 = m := by omega
    rw [h1, h2, Nat.add_sub_cancel, show 2 * r + 1 - 1 = 2 * r by omega]
    ring

/-- Cleared-denominator polynomial inequalities implying `HolesCond`. -/
theorem holesCond_of_poly {p q N M : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hqo : Odd q) (hN : Odd N)
    (hM : Odd M) (hN11 : 11 ≤ N) (hM3 : 3 ≤ M)
    (h2 : 2 * p ^ 2 + N * M + p * (N + 11) ≤ 2 * p * (M - 1) * (N - 2))
    (h3 : 2 * N * M + p * (N + 19) ≤ 2 * p * (M - 1) * (N - 2))
    (h4 : 2 * p * (p - 1) ^ 2 + p * M * (N + 1) + (p - 1) * (q * M * N + 2 * p) +
        p * (p - 1) * (N + 9) ≤ p * (p - 1) * ((q - 1) * M - 2) * (N - 2)) :
    HolesCond p q N M := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := holesCond_bounds hp hqo hN hM
  set c0 := (p * N * (q * M) - 1) / 2 / (q * p ^ 2)
  set cW0 := (p * N * (q * M) - 1) / 2 / p ^ 2
  set numH := (M - 1) / 2 * (N + 1) + ((p * N - 1) / 2 + p) / p
  set F := (q * M - 1) / 2 - (M - 1) / 2 - 1
  have h2p : 0 < 2 * p := by omega
  have h2pp : 0 < 2 * p * (p - 1) := Nat.mul_pos h2p (by omega)
  refine ⟨hN11, ?_, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_left ?_ h2p
    calc 2 * p * (p + (c0 + 1) + ((N + 1) / 2 + 4))
        = 2 * p ^ 2 + 2 * p * c0 + p * (2 * ((N + 1) / 2)) + 10 * p := by ring
      _ ≤ 2 * p ^ 2 + N * M + p * (N + 1) + 10 * p := by rw [hb4]; omega
      _ = 2 * p ^ 2 + N * M + p * (N + 11) := by ring
      _ ≤ 2 * p * (M - 1) * (N - 2) := h2
      _ = 2 * p * ((M - 1) * (N - 2)) := by ring
  · refine Nat.le_of_mul_le_mul_left ?_ h2p
    calc 2 * p * (2 * (c0 + 1) + 3 + ((N + 1) / 2 + 4))
        = 2 * (2 * p * c0) + p * (2 * ((N + 1) / 2)) + 18 * p := by ring
      _ ≤ 2 * (N * M) + p * (N + 1) + 18 * p := by rw [hb4]; omega
      _ = 2 * N * M + p * (N + 19) := by ring
      _ ≤ 2 * p * (M - 1) * (N - 2) := h3
      _ = 2 * p * ((M - 1) * (N - 2)) := by ring
  · refine Nat.le_of_mul_le_mul_left ?_ h2pp
    have hH : numH / (p - 1) * (p - 1) ≤ numH := Nat.div_mul_le_self numH (p - 1)
    have hqM : 2 ≤ (q - 1) * M :=
      (by norm_num : 2 ≤ 2 * 3).trans (Nat.mul_le_mul (by omega) hM3)
    have h2F : 2 * F = (q - 1) * M - 2 := by
      have : 1 ≤ (q * M - 1) / 2 - (M - 1) / 2 := by omega
      omega
    have hstep1 : 2 * p * (p - 1) * (numH / (p - 1)) ≤ p * (M * (N + 1)) := by
      calc 2 * p * (p - 1) * (numH / (p - 1))
          = p * (2 * (numH / (p - 1) * (p - 1))) := by ring
        _ ≤ p * (2 * numH) := Nat.mul_le_mul_left p (by omega)
        _ ≤ p * (M * (N + 1)) := Nat.mul_le_mul_left p hb3
    have hstep2 : 2 * p * (p - 1) * cW0 ≤ (p - 1) * (q * M * N) := by
      calc 2 * p * (p - 1) * cW0 = (p - 1) * (2 * p * cW0) := by ring
        _ ≤ (p - 1) * (q * M * N) := Nat.mul_le_mul_left (p - 1) hb2
    calc 2 * p * (p - 1) * (p - 1 + numH / (p - 1) + (cW0 + 1) + ((N + 1) / 2 + 4))
        = 2 * p * (p - 1) ^ 2 + 2 * p * (p - 1) * (numH / (p - 1)) + 2 * p * (p - 1) * cW0 +
          2 * p * (p - 1) + p * (p - 1) * (2 * ((N + 1) / 2)) + 8 * p * (p - 1) := by ring
      _ ≤ 2 * p * (p - 1) ^ 2 + p * (M * (N + 1)) + (p - 1) * (q * M * N) +
          2 * p * (p - 1) + p * (p - 1) * (N + 1) + 8 * p * (p - 1) := by
            rw [hb4]; omega
      _ = 2 * p * (p - 1) ^ 2 + p * M * (N + 1) + (p - 1) * (q * M * N + 2 * p) +
          p * (p - 1) * (N + 9) := by ring
      _ ≤ p * (p - 1) * ((q - 1) * M - 2) * (N - 2) := h4
      _ = 2 * p * (p - 1) * (F * (N - 2)) := by rw [← h2F]; ring

/-- Polynomial verification for `M ≥ 9` (`p ≠ q` odd primes, `11 ≤ N`, `p ≤ N`). -/
theorem holesCond_ge9 {p q N M : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hqo : Odd q) (hN : Odd N)
    (hM : Odd M) (hpq : 5 ≤ p ∨ 5 ≤ q) (hN11 : 11 ≤ N) (hpN : p ≤ N) (hM9 : 9 ≤ M) :
    HolesCond p q N M := by
  refine holesCond_of_poly hp hq hqo hN hM hN11 (by omega) ?_ ?_ ?_
  · zify [show 1 ≤ M by omega, show 2 ≤ N by omega]
    have h1 : (p : ℤ) ^ 2 ≤ p * N := by nlinarith
    have h2 : (M - 5 : ℤ) * (N - 4) ≥ 28 := by nlinarith
    have h3 : ((p : ℤ) - 1) * (M * N) ≥ 0 := mul_nonneg (by omega) (by positivity)
    nlinarith
  · zify [show 1 ≤ M by omega, show 2 ≤ N by omega]
    have h1 : (M - 3 : ℤ) * (N - 4) ≥ 42 := by nlinarith
    have h2 : ((p : ℤ) - 2) * (M * N) ≥ 0 := mul_nonneg (by omega) (by positivity)
    nlinarith
  · have hqM2 : 2 ≤ (q - 1) * M :=
      (by norm_num : 2 ≤ 2 * 9).trans (Nat.mul_le_mul (by omega) hM9)
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 2 ≤ N by omega, hqM2]
    have hpos : (0 : ℤ) ≤ (p - 1) * N - 2 * p := by nlinarith
    by_cases hp5 : 5 ≤ p
    · have hqp : (3 : ℤ) * M * ((p - 1) * N - 2 * p) ≤ q * M * ((p - 1) * N - 2 * p) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hpos
      have h1 : (p : ℤ) * (N + 1) ≤ 2 * (p - 1) * N := by nlinarith
      have h1' : (p : ℤ) * M * (N + 1) ≤ 2 * (p - 1) * (M * N) := by
        calc (p : ℤ) * M * (N + 1) = M * (p * (N + 1)) := by ring
          _ ≤ M * (2 * (p - 1) * N) := mul_le_mul_of_nonneg_left h1 (by omega)
          _ = 2 * (p - 1) * (M * N) := by ring
      have h2 : (p : ℤ) * (p - 1) ≤ p * N := by nlinarith
      have h2' : 2 * (p : ℤ) * (p - 1) ^ 2 ≤ (p - 1) * (2 * p * N) := by
        have := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ 2 * (p - 1) by omega)
        linarith
      have h3 : (M - 5 : ℤ) * (N - 4) ≥ 28 := by nlinarith
      have h4 : ((p : ℤ) - 1) * (p * (M * N - 4 * M - 5 * N - 7)) ≥ 0 := by
        have : (0 : ℤ) ≤ M * N - 4 * M - 5 * N - 7 := by nlinarith
        exact mul_nonneg (by omega) (mul_nonneg (by omega) this)
      have h5 : ((p : ℤ) - 1) * ((p - 5) * (M * N)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by positivity))
      have hq' := mul_le_mul_of_nonneg_left hqp (show (0 : ℤ) ≤ p - 1 by omega)
      nlinarith
    · have hq5 : 5 ≤ q := hpq.resolve_left hp5
      have hqp : (5 : ℤ) * M * ((p - 1) * N - 2 * p) ≤ q * M * ((p - 1) * N - 2 * p) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hpos
      have hq' := mul_le_mul_of_nonneg_left hqp (show (0 : ℤ) ≤ p - 1 by omega)
      have h3p : p = 3 ∨ p = 4 := by omega
      rcases h3p with rfl | rfl
      · have : (M - 5 : ℤ) * (N - 5) ≥ 24 := by nlinarith
        norm_num at hq' ⊢; nlinarith
      · have : (M - 5 : ℤ) * (N - 5) ≥ 24 := by nlinarith
        norm_num at hq' ⊢; nlinarith

/-- Helper: `HolesCond p 3 N 3` from the three clean regimes. -/
theorem holesCond_M3 {p N : ℕ} (hp : 5 ≤ p) (hN : Odd N) (hpN : p ≤ N)
    (hreg : 31 ≤ p ∨ (7 ≤ p ∧ p ^ 2 ≤ N) ∨ (p = 5 ∧ 125 ≤ N)) :
    HolesCond p 3 N 3 := by
  have hN11 : 11 ≤ N := by rcases hreg with h | ⟨h1, h2⟩ | ⟨_, h2⟩ <;> nlinarith
  refine holesCond_of_poly (by omega) (by omega) ⟨1, rfl⟩ hN ⟨1, rfl⟩ hN11 le_rfl ?_ ?_ ?_
  · rcases hreg with h | ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · zify [show 2 ≤ N by omega]; nlinarith
    · zify [show 2 ≤ N by omega]; nlinarith
    · omega
  · rcases hreg with h | ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · zify [show 2 ≤ N by omega]; nlinarith
    · zify [show 2 ≤ N by omega]; nlinarith
    · omega
  · rcases hreg with h | ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · zify [show 1 ≤ p by omega, show 2 ≤ N by omega]
      have hP : ((p : ℤ) - 31) * (p * (p - 1)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      have hPN : ((N : ℤ) - p) * (p * (p - 1)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      nlinarith
    · zify [show 1 ≤ p by omega, show 2 ≤ N by omega]
      have hN2 : (p : ℤ) ^ 2 ≤ N := by exact_mod_cast h2
      have h1' : (p : ℤ) * (p - 1) * (N - p ^ 2) ≥ 0 :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by linarith)
      have h2' : ((p : ℤ) - 7) * (p ^ 2 * (p - 1)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (sq_nonneg _) (by omega))
      nlinarith
    · omega

/-- Helper: `HolesCond p 5 N 5` from the three clean regimes. -/
theorem holesCond_M5 {p N : ℕ} (hp : 3 ≤ p) (hN : Odd N) (hpN : p ≤ N)
    (hreg : 17 ≤ p ∨ (7 ≤ p ∧ p ^ 2 ≤ N) ∨ (p = 3 ∧ 81 ≤ N)) :
    HolesCond p 5 N 5 := by
  have hN11 : 11 ≤ N := by rcases hreg with h | ⟨h1, h2⟩ | ⟨_, h2⟩ <;> nlinarith
  refine holesCond_of_poly hp (by omega) ⟨2, rfl⟩ hN ⟨2, rfl⟩ hN11 (by omega) ?_ ?_ ?_
  · rcases hreg with h | ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · zify [show 2 ≤ N by omega]; nlinarith
    · zify [show 2 ≤ N by omega]; nlinarith
    · omega
  · rcases hreg with h | ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · zify [show 2 ≤ N by omega]; nlinarith
    · zify [show 2 ≤ N by omega]; nlinarith
    · omega
  · rcases hreg with h | ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · zify [show 1 ≤ p by omega, show 2 ≤ N by omega]
      have hP : ((p : ℤ) - 17) * (p * (p - 1)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      have hPN : ((N : ℤ) - p) * (p * (p - 1)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      nlinarith
    · zify [show 1 ≤ p by omega, show 2 ≤ N by omega]
      have hN2 : (p : ℤ) ^ 2 ≤ N := by exact_mod_cast h2
      have h1' : (p : ℤ) * (p - 1) * (N - p ^ 2) ≥ 0 :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by linarith)
      have h2' : ((p : ℤ) - 7) * (p ^ 2 * (p - 1)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (sq_nonneg _) (by omega))
      nlinarith
    · omega

/-- Helper: `HolesCond p 7 N 7` from the three clean regimes. -/
theorem holesCond_M7 {p N : ℕ} (hp : 3 ≤ p) (hN : Odd N) (hpN : p ≤ N)
    (hreg : 13 ≤ p ∨ (5 ≤ p ∧ p ^ 2 ≤ N) ∨ (p = 3 ∧ 27 ≤ N)) :
    HolesCond p 7 N 7 := by
  have hN11 : 11 ≤ N := by rcases hreg with h | ⟨h1, h2⟩ | ⟨_, h2⟩ <;> nlinarith
  refine holesCond_of_poly hp (by omega) ⟨3, rfl⟩ hN ⟨3, rfl⟩ hN11 (by omega) ?_ ?_ ?_
  · rcases hreg with h | ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · zify [show 2 ≤ N by omega]; nlinarith
    · zify [show 2 ≤ N by omega]; nlinarith
    · omega
  · rcases hreg with h | ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · zify [show 2 ≤ N by omega]; nlinarith
    · zify [show 2 ≤ N by omega]; nlinarith
    · omega
  · rcases hreg with h | ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · zify [show 1 ≤ p by omega, show 2 ≤ N by omega]
      have hP : ((p : ℤ) - 13) * (p * (p - 1)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      have hPN : ((N : ℤ) - p) * (p * (p - 1)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      nlinarith
    · zify [show 1 ≤ p by omega, show 2 ≤ N by omega]
      have hN2 : (p : ℤ) ^ 2 ≤ N := by exact_mod_cast h2
      have h1' : (p : ℤ) * (p - 1) * (N - p ^ 2) ≥ 0 :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by linarith)
      have h2' : ((p : ℤ) - 5) * (p ^ 2 * (p - 1)) ≥ 0 :=
        mul_nonneg (by omega) (mul_nonneg (sq_nonneg _) (by omega))
      nlinarith
    · omega

/-- Helper: `a = 2` vs `a ≥ 3` gives `p ^ 2 ≤ p ^ (a - 1)`. -/
theorem sq_le_pow_pred {p a : ℕ} (hp : 1 ≤ p) (ha : 3 ≤ a) : p ^ 2 ≤ p ^ (a - 1) :=
  Nat.pow_le_pow_right hp (by omega)

/-- **Numeric supply theorem.** Every `(p, q, a, b)` with `q ^ b < p ^ a` and `p ^ a q ^ b ∉ EXC_H`
satisfies `HolesCond p q (p ^ (a - 1)) (q ^ (b - 1))`. -/
theorem holes_numeric {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (ha : 2 ≤ a) (hb : 2 ≤ b) (hlt : q ^ b < p ^ a) (hnot : p ^ a * q ^ b ∉ EXC_H) :
    HolesCond p q (p ^ (a - 1)) (q ^ (b - 1)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpo : Odd p := odd_of_prime hp hp2
  have hqo : Odd q := odd_of_prime hq hq2
  set N := p ^ (a - 1) with hNdef
  set M := q ^ (b - 1) with hMdef
  have hNo : Odd N := hpo.pow
  have hMo : Odd M := hqo.pow
  have hpN : p ≤ N := by
    rw [hNdef]; exact Nat.le_self_pow (by omega) p
  have hqM : q ≤ M := by
    rw [hMdef]; exact Nat.le_self_pow (by omega) q
  have hP : p ^ a = p * N := pow_eq_mul_pow_pred (by omega)
  have hQ : q ^ b = q * M := pow_eq_mul_pow_pred (by omega)
  have hM3 : 3 ≤ M := hq3.trans hqM
  -- Split by `M = 3`, `M = 5`, `M = 7`, or `9 ≤ M`
  rcases (show M = 3 ∨ M = 5 ∨ M = 7 ∨ 9 ≤ M by
    obtain ⟨m, hm⟩ := hMo; omega) with hM | hM | hM | hM9
  · -- `M = 3`, so `q = 3, b = 2, Q = 9`
    have hqeq : q = 3 := by omega
    subst hqeq
    have hb2 : b = 2 := by
      by_contra h
      have : 9 ≤ 3 ^ (b - 1) := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    subst hb2
    have hQ9 : (3 : ℕ) ^ 2 = 9 := by norm_num
    have hp5 : 5 ≤ p := by
      have : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
      omega
    by_cases hp31 : 31 ≤ p
    · rw [hM]; exact holesCond_M3 hp5 hNo hpN (Or.inl hp31)
    by_cases ha3 : 3 ≤ a
    · by_cases hp7 : 7 ≤ p
      · rw [hM]
        exact holesCond_M3 hp5 hNo hpN
          (Or.inr (Or.inl ⟨hp7, sq_le_pow_pred hp.pos ha3⟩))
      · have hp5eq : p = 5 := by
          have : p ≠ 6 := fun h => absurd (h ▸ hp) (by decide)
          omega
        subst hp5eq
        have ha4 : 4 ≤ a := by
          by_contra h
          have hae : a = 3 := by omega
          subst hae
          exact hnot (by decide)
        have hN125 : 125 ≤ 5 ^ (a - 1) := by
          calc 125 = 5 ^ 3 := by norm_num
            _ ≤ 5 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [hM]; exact holesCond_M3 le_rfl hNo hpN (Or.inr (Or.inr ⟨rfl, hN125⟩))
    · have ha2 : a = 2 := by omega
      subst ha2
      have hkey : ∀ r < 31, 5 ≤ r ∧ r.Prime →
          r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by decide
      rcases hkey p (by omega) ⟨hp5, hp⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by decide : 5 ^ 2 * 3 ^ 2 ∈ EXC_H) hnot
      · exact absurd (by decide : 7 ^ 2 * 3 ^ 2 ∈ EXC_H) hnot
      · exact absurd (by decide : 11 ^ 2 * 3 ^ 2 ∈ EXC_H) hnot
      · exact absurd (by decide : 13 ^ 2 * 3 ^ 2 ∈ EXC_H) hnot
      · exact absurd (by decide : 17 ^ 2 * 3 ^ 2 ∈ EXC_H) hnot
      · exact absurd (by decide : 19 ^ 2 * 3 ^ 2 ∈ EXC_H) hnot
      · exact absurd (by decide : 23 ^ 2 * 3 ^ 2 ∈ EXC_H) hnot
      · decide
  · -- `M = 5`, so `q = 5, b = 2, Q = 25`
    have hqeq : q = 5 := by
      have : q ≠ 3 := by
        rintro rfl
        have : 3 ∣ 3 ^ (b - 1) := dvd_pow_self 3 (by omega)
        omega
      have : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
      omega
    subst hqeq
    have hb2 : b = 2 := by
      by_contra h
      have : 25 ≤ 5 ^ (b - 1) := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    subst hb2
    by_cases hp17 : 17 ≤ p
    · rw [hM]; exact holesCond_M5 hp3 hNo hpN (Or.inl hp17)
    by_cases hp3eq : p = 3
    · subst hp3eq
      have ha5 : 5 ≤ a := by
        by_contra h
        rcases (show a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl | rfl | rfl
        · norm_num at hlt
        · exact hnot (by decide)
        · exact hnot (by decide)
      have hN81 : 81 ≤ 3 ^ (a - 1) := by
        calc 81 = 3 ^ 4 := by norm_num
          _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hM]; exact holesCond_M5 le_rfl hNo hpN (Or.inr (Or.inr ⟨rfl, hN81⟩))
    · have hp7 : 7 ≤ p := by
        have : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
        have : p ≠ 6 := fun h => absurd (h ▸ hp) (by decide)
        omega
      by_cases ha3 : 3 ≤ a
      · rw [hM]
        exact holesCond_M5 hp3 hNo hpN
          (Or.inr (Or.inl ⟨hp7, sq_le_pow_pred hp.pos ha3⟩))
      · have ha2 : a = 2 := by omega
        subst ha2
        have hkey : ∀ r < 17, 7 ≤ r ∧ r.Prime → r = 7 ∨ r = 11 ∨ r = 13 := by decide
        rcases hkey p (by omega) ⟨hp7, hp⟩ with rfl | rfl | rfl
        · exact absurd (by decide : 7 ^ 2 * 5 ^ 2 ∈ EXC_H) hnot
        · exact absurd (by decide : 11 ^ 2 * 5 ^ 2 ∈ EXC_H) hnot
        · exact absurd (by decide : 13 ^ 2 * 5 ^ 2 ∈ EXC_H) hnot
  · -- `M = 7`, so `q = 7, b = 2, Q = 49`
    have hqeq : q = 7 := by
      have : ¬ 3 ∣ 7 := by norm_num
      have : ¬ 5 ∣ 7 := by norm_num
      have h3 : q ≠ 3 := by
        rintro rfl
        have : 3 ∣ 3 ^ (b - 1) := dvd_pow_self 3 (by omega)
        omega
      have h5 : q ≠ 5 := by
        rintro rfl
        have : 5 ∣ 5 ^ (b - 1) := dvd_pow_self 5 (by omega)
        omega
      have h4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
      have h6 : q ≠ 6 := fun h => absurd (h ▸ hq) (by decide)
      omega
    subst hqeq
    have hb2 : b = 2 := by
      by_contra h
      have : 49 ≤ 7 ^ (b - 1) := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ 7 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    subst hb2
    by_cases hp13 : 13 ≤ p
    · rw [hM]; exact holesCond_M7 hp3 hNo hpN (Or.inl hp13)
    by_cases hp3eq : p = 3
    · subst hp3eq
      have ha4 : 4 ≤ a := by
        by_contra h
        rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl <;> norm_num at hlt
      have hN27 : 27 ≤ 3 ^ (a - 1) := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hM]; exact holesCond_M7 le_rfl hNo hpN (Or.inr (Or.inr ⟨rfl, hN27⟩))
    · have hp5 : 5 ≤ p := by
        have : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
        omega
      by_cases ha3 : 3 ≤ a
      · rw [hM]
        exact holesCond_M7 hp3 hNo hpN
          (Or.inr (Or.inl ⟨hp5, sq_le_pow_pred hp.pos ha3⟩))
      · have ha2 : a = 2 := by omega
        subst ha2
        have hkey : ∀ r < 13, 5 ≤ r ∧ r.Prime → r = 5 ∨ r = 7 ∨ r = 11 := by decide
        rcases hkey p (by omega) ⟨hp5, hp⟩ with rfl | rfl | rfl
        · norm_num at hlt
        · exact absurd rfl hpq
        · exact absurd (by decide : 11 ^ 2 * 7 ^ 2 ∈ EXC_H) hnot
  · -- `9 ≤ M`: first prove `11 ≤ N`
    have hN11 : 11 ≤ N := by
      have hQ27 : 27 ≤ q ^ b := by nlinarith
      by_contra hltN
      obtain ⟨n, hn⟩ := hNo
      rcases (show N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 9 by
        have : 3 ≤ N := hp3.trans hpN; omega) with hN | hN | hN | hN
      · nlinarith
      · nlinarith
      · have hp7 : p = 7 := by
          have h3 : p ≠ 3 := by
            rintro rfl; have := dvd_pow_self 3 (show a - 1 ≠ 0 by omega); omega
          have h5 : p ≠ 5 := by
            rintro rfl; have := dvd_pow_self 5 (show a - 1 ≠ 0 by omega); omega
          have h4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
          have h6 : p ≠ 6 := fun h => absurd (h ▸ hp) (by decide)
          omega
        subst hp7
        have ha2 : a = 2 := by
          by_contra h
          have : 49 ≤ 7 ^ (a - 1) := by
            calc 49 = 7 ^ 2 := by norm_num
              _ ≤ 7 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        subst ha2
        have hQlt49 : q * M < 49 := by rw [← hQ]; exact hlt
        have hqeq : q = 3 := by
          have : q < 6 := by nlinarith
          have : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
          have : q ≠ 5 := by
            rintro rfl
            have h5M : 5 ∣ M := dvd_pow_self 5 (by omega)
            omega
          omega
        subst hqeq
        have hb3 : b = 3 := by
          by_contra h
          rcases (show b = 2 ∨ 4 ≤ b by omega) with rfl | hb4
          · norm_num at hM9
          · have : 81 ≤ 3 ^ b := by
              calc 81 = 3 ^ 4 := by norm_num
                _ ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) hb4
            omega
        subst hb3
        exact hnot (by decide)
      · have hp3eq : p = 3 := by
          have h5 : p ≠ 5 := by
            rintro rfl; have := dvd_pow_self 5 (show a - 1 ≠ 0 by omega); omega
          have h7 : p ≠ 7 := by
            rintro rfl; have := dvd_pow_self 7 (show a - 1 ≠ 0 by omega); omega
          have h4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
          have h6 : p ≠ 6 := fun h => absurd (h ▸ hp) (by decide)
          have h8 : p ≠ 8 := fun h => absurd (h ▸ hp) (by decide)
          have h9 : p ≠ 9 := fun h => absurd (h ▸ hp) (by decide)
          omega
        subst hp3eq
        have hP27 : 3 ^ a = 27 := by omega
        omega
    have hpq5 : 5 ≤ p ∨ 5 ≤ q := by
      have hp4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
      have hq4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
      omega
    exact holesCond_ge9 hp3 hq3 hqo hNo hMo hpq5 hN11 hpN hM9

end Numeric

/-! ### Supply accounting and closing `pbase_holes` -/

section Close

/-- CRT cardinality bound: elements of `[0, L]` in a single class modulo `d₁` and modulo `d₂`
(with `gcd(d₁, d₂) = 1`) number at most `L / (d₁ * d₂) + 1`. -/
theorem card_le_of_mod_eq_coprime {S : Finset ℕ} {d₁ d₂ L r₁ r₂ : ℕ}
    (hcop : Nat.Coprime d₁ d₂) (hS : ∀ x ∈ S, x ≤ L ∧ x % d₁ = r₁ ∧ x % d₂ = r₂) :
    S.card ≤ L / (d₁ * d₂) + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  refine card_le_of_mod_eq (d := d₁ * d₂) (L := L) (r := x₀ % (d₁ * d₂)) fun x hx => ?_
  refine ⟨(hS x hx).1, ?_⟩
  have h1 : x ≡ x₀ [MOD d₁] := (hS x hx).2.1.trans (hS x₀ hx₀).2.1.symm
  have h2 : x ≡ x₀ [MOD d₂] := (hS x hx).2.2.trans (hS x₀ hx₀).2.2.symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩

/-- Row `y` has `p ^ (a - 1)` lifts divisible by `p`, all covered by `D'`; hence the used lifts
prime to `p` number at most `B - p ^ (a - 1)`. -/
theorem card_used_not_dvd {k p q a B y : ℕ}
    (D' : PDecomp (p ^ a * (2 * k + 1)) (fun z => q ∣ fold (2 * k + 1) z ∧ ¬ p ∣ z))
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ 2 * k + 1)
    (hy1 : 1 ≤ y) (hyk : y ≤ k)
    (hB : ∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z) → s ⊆ lifts (2 * k + 1) (p ^ a) y → s.card ≤ B) :
    ∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z ∧ ¬ p ∣ z) → s ⊆ lifts (2 * k + 1) (p ^ a) y →
      s.card + p ^ (a - 1) ≤ B := by
  classical
  intro s hs hsub
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hPo : Odd (p ^ a) := (odd_of_prime hp hp2).pow
  set Dp := (lifts (2 * k + 1) (p ^ a) y).filter (p ∣ ·) with hDp
  have hDp_use : ∀ z ∈ Dp, D'.Uses z := by
    intro z hz
    obtain ⟨hzl, hzp⟩ := mem_filter.mp hz
    have hIcc : z ∈ Icc 1 ((p ^ a * (2 * k + 1) - 1) / 2) :=
      mem_Icc.mpr (mem_Icc_of_mem_lifts hm hPo hy1 (by omega) hzl)
    have hncop : ¬ Nat.Coprime z (p ^ a * (2 * k + 1)) := fun hcop => by
      have hd : p ∣ Nat.gcd z (p ^ a * (2 * k + 1)) :=
        Nat.dvd_gcd hzp ((dvd_pow_self p (by omega)).mul_right _)
      rw [hcop] at hd
      exact hp.one_lt.ne' (Nat.dvd_one.mp hd)
    exact D'.cov z hIcc hncop (fun h => h.2 hzp)
  have hdisj : Disjoint s Dp := disjoint_left.mpr fun z hzs hzD =>
    (hs z hzs).2 (mem_filter.mp hzD).2
  have hunion : (s ∪ Dp).card ≤ B := hB (s ∪ Dp)
    (fun z hz => (mem_union.mp hz).elim (fun h => (hs z h).1) (hDp_use z))
    (union_subset hsub (filter_subset _ _))
  rw [card_union_of_disjoint hdisj] at hunion
  have hDpc : Dp.card = p ^ (a - 1) :=
    card_filter_dvd_lifts_pow hp hp2 ha hpm hm hy1 (by omega)
  omega

/-- Residue of a forward lift of `y` modulo `q` when `q ∣ m`. -/
theorem fwdLift_mod_eq {m q y c : ℕ} (hqm : q ∣ m) : fwdLift m y c % q = y % q := by
  unfold fwdLift
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hqm]
  simp

/-- Residue of a backward lift of `y` modulo `q` when `q ∣ m` and `1 ≤ y < q` or general `y`. -/
theorem bwdLift_mod_one {m q y c : ℕ} (hq : 3 ≤ q) (hqm : q ∣ m) (hc : 1 ≤ c) (hym : y ≤ m)
    (hy : y % q = 1) : bwdLift m y c % q = q - 1 := by
  unfold bwdLift
  have hcm : y ≤ c * m := hym.trans (Nat.le_mul_of_pos_left m (by omega))
  have h0 : (c * m - y + y) % q = 0 := by
    rw [Nat.sub_add_cancel hcm]
    exact Nat.mod_eq_zero_of_dvd (hqm.mul_left c)
  rw [Nat.add_mod, hy] at h0
  have hlt : (c * m - y) % q < q := Nat.mod_lt _ (by omega)
  generalize (c * m - y) % q = r at hlt h0 ⊢
  rcases Nat.lt_or_ge (r + 1) q with h | h
  · rw [Nat.mod_eq_of_lt h] at h0; omega
  · omega

theorem bwdLift_mod_pred {m q y c : ℕ} (hq : 3 ≤ q) (hqm : q ∣ m) (hc : 1 ≤ c) (hym : y ≤ m)
    (hy : y % q = q - 1) : bwdLift m y c % q = 1 := by
  unfold bwdLift
  have hcm : y ≤ c * m := hym.trans (Nat.le_mul_of_pos_left m (by omega))
  have h0 : (c * m - y + y) % q = 0 := by
    rw [Nat.sub_add_cancel hcm]
    exact Nat.mod_eq_zero_of_dvd (hqm.mul_left c)
  rw [Nat.add_mod, hy] at h0
  have hlt : (c * m - y) % q < q := Nat.mod_lt _ (by omega)
  generalize (c * m - y) % q = r at hlt h0 ⊢
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [zero_add, Nat.mod_eq_of_lt (by omega)] at h0; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0; omega

/-- At least `M` rows in `[1, (q * M - 1) / 2]` satisfy `y % q = 1 ∨ y % q = q - 1`. -/
theorem card_rows_pm_one {q M : ℕ} (hq : 3 ≤ q) (hM : Odd M) :
    M ≤ ((Icc 1 ((q * M - 1) / 2)).filter (fun y => y % q = 1 ∨ y % q = q - 1)).card := by
  obtain ⟨s, rfl⟩ := hM
  set k := (q * (2 * s + 1) - 1) / 2
  have hk : s * q + (q - 1) / 2 ≤ k := by
    have hqeq : q * (2 * s + 1) = 2 * (s * q) + q := by ring
    have : 2 * ((q - 1) / 2) ≤ q - 1 := by omega
    omega
  set S1 := (range (s + 1)).image (fun j => j * q + 1)
  set S2 := (range s).image (fun j => (j + 1) * q - 1)
  have hinj1 : Set.InjOn (fun j => j * q + 1) (range (s + 1) : Set ℕ) := fun a _ b _ h => by
    dsimp only at h
    have : a * q = b * q := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have hinj2 : Set.InjOn (fun j => (j + 1) * q - 1) (range s : Set ℕ) := fun a _ b _ h => by
    dsimp only at h
    have h1 : 1 ≤ (a + 1) * q := Nat.mul_pos (by omega) (by omega)
    have h2 : 1 ≤ (b + 1) * q := Nat.mul_pos (by omega) (by omega)
    have : (a + 1) * q = (b + 1) * q := by omega
    have := Nat.eq_of_mul_eq_mul_right (by omega) this
    omega
  have hmod1 : ∀ x ∈ S1, x % q = 1 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : ∀ x ∈ S2, x % q = q - 1 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    have : (j + 1) * q - 1 = j * q + (q - 1) := by
      have : (j + 1) * q = j * q + q := by ring
      omega
    rw [this, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hdisj : Disjoint S1 S2 := disjoint_left.mpr fun x h1 h2 => by
    have := hmod1 x h1; have := hmod2 x h2; omega
  have hsub : S1 ∪ S2 ⊆ (Icc 1 k).filter (fun y => y % q = 1 ∨ y % q = q - 1) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hj' := mem_range.mp hj
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, Or.inl (hmod1 _ (mem_image_of_mem _ hj))⟩
      have : j * q ≤ s * q := Nat.mul_le_mul_right q (by omega)
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hj' := mem_range.mp hj
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, Or.inr (hmod2 _ (mem_image_of_mem _ hj))⟩
      · have : 3 ≤ (j + 1) * q := (by omega : 3 ≤ 1 * q).trans (Nat.mul_le_mul_right q (by omega))
        omega
      · have : (j + 1) * q ≤ s * q := Nat.mul_le_mul_right q (by omega)
        omega
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj1, card_image_of_injOn hinj2,
    card_range, card_range] at hc
  omega

/-- Per-row supply lower bound after removing the reserved set `Res`. -/
theorem card_supply_sdiff_res {k p q a t : ℕ}
    (D' : PDecomp (p ^ a * (2 * k + 1)) (fun z => q ∣ fold (2 * k + 1) z ∧ ¬ p ∣ z))
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ 2 * k + 1)
    (ht1 : 1 ≤ t) (ht : t < p) {Res S : Finset ℕ}
    (hS : ∀ y ∈ S, 1 ≤ y ∧ y ≤ k)
    (h1 : (Res ∩ lifts (2 * k + 1) (p ^ a) 1).card ≤ 3)
    (h2 : (Res ∩ lifts (2 * k + 1) (p ^ a) 2).card ≤ 1)
    (hother : ∀ y ∈ S, y ≠ 1 → y ≠ 2 → Disjoint Res (lifts (2 * k + 1) (p ^ a) y))
    (hu1 : ∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z ∧ ¬ p ∣ z) →
      s ⊆ lifts (2 * k + 1) (p ^ a) 1 → s.card ≤ 1)
    (hu2 : ∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z ∧ ¬ p ∣ z) →
      s ⊆ lifts (2 * k + 1) (p ^ a) 2 → s.card ≤ (p ^ (a - 1) + 1) / 2 + 1)
    (hgen : ∀ y ∈ S, y ≠ 1 → y ≠ 2 → ∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z ∧ ¬ p ∣ z) →
      s ⊆ lifts (2 * k + 1) (p ^ a) y → s.card ≤ 1) :
    S.card * (p ^ (a - 1) - 2) ≤
      ((supplyU D' (2 * k + 1) (p ^ a) p t S) \ Res).card + ((p ^ (a - 1) + 1) / 2 + 4) := by
  classical
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  set N := p ^ (a - 1)
  set f : ℕ → Finset ℕ := fun y =>
    (((lifts (2 * k + 1) (p ^ a) y).filter (· % p = t)).filter (fun x => ¬ D'.Uses x)) \ Res
  have hU : (supplyU D' (2 * k + 1) (p ^ a) p t S) \ Res = S.biUnion f := by
    ext x
    simp only [mem_sdiff, mem_supplyU, mem_biUnion, f, mem_filter]
    constructor
    · rintro ⟨⟨y, hy, hl, hxt, hnu⟩, hnr⟩
      exact ⟨y, hy, ⟨⟨hl, hxt⟩, hnu⟩, hnr⟩
    · rintro ⟨y, hy, ⟨⟨hl, hxt⟩, hnu⟩, hnr⟩
      exact ⟨⟨y, hy, hl, hxt, hnu⟩, hnr⟩
  have hdis : (S : Set ℕ).PairwiseDisjoint f := by
    intro y hy y' hy' hne
    obtain ⟨hy1, hyk⟩ := hS y hy
    obtain ⟨hy1', hyk'⟩ := hS y' hy'
    exact disjoint_of_subset_left
      (sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _)))
      (disjoint_of_subset_right
        (sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _)))
        (disjoint_lifts hm hy1 (by omega) hy1' (by omega) hne))
  rw [hU, card_biUnion hdis]
  set g : ℕ → ℕ := fun y => if y = 1 then 3 else if y = 2 then (N + 1) / 2 + 1 else 0
  have hnp : ∀ x, x % p = t → ¬ p ∣ x := fun x hx hd => by
    have := Nat.mod_eq_zero_of_dvd hd; omega
  have hrow : ∀ y ∈ S, N - 2 ≤ (f y).card + g y := by
    intro y hy
    obtain ⟨hy1, hyk⟩ := hS y hy
    set A := (lifts (2 * k + 1) (p ^ a) y).filter (· % p = t)
    set Af := A.filter (fun x => ¬ D'.Uses x)
    have hAc : N - 1 ≤ A.card := (card_lifts_cls hp hp2 ha hpm hm hy1 (by omega) ht (y := y)).1
    have hsplit : (A.filter D'.Uses).card + Af.card = A.card :=
      card_filter_add_card_filter_not D'.Uses
    have hfy : (f y).card + (Res ∩ lifts (2 * k + 1) (p ^ a) y).card ≥ Af.card := by
      have hsub : Af \ (Res ∩ lifts (2 * k + 1) (p ^ a) y) ⊆ f y := by
        intro x hx
        obtain ⟨hxAf, hxnr⟩ := mem_sdiff.mp hx
        refine mem_sdiff.mpr ⟨hxAf, fun hxR => hxnr (mem_inter.mpr ⟨hxR, ?_⟩)⟩
        exact (mem_filter.mp (mem_filter.mp hxAf).1).1
      have := card_le_card hsub
      have := card_sdiff_add_card_inter Af (Res ∩ lifts (2 * k + 1) (p ^ a) y)
      have := card_le_card (inter_subset_right (s₁ := Af) (s₂ := Res ∩ lifts (2 * k + 1) (p ^ a) y))
      omega
    have hAu_sub : A.filter D'.Uses ⊆ lifts (2 * k + 1) (p ^ a) y :=
      fun z hz => (mem_filter.mp (mem_filter.mp hz).1).1
    have hAu_p : ∀ z ∈ A.filter D'.Uses, D'.Uses z ∧ ¬ p ∣ z := fun z hz =>
      ⟨(mem_filter.mp hz).2, hnp z (mem_filter.mp (mem_filter.mp hz).1).2⟩
    by_cases hy1eq : y = 1
    · subst hy1eq
      have hused : (A.filter D'.Uses).card ≤ 1 := hu1 _ hAu_p hAu_sub
      simp only [g, ite_true]
      omega
    by_cases hy2eq : y = 2
    · subst hy2eq
      have hused : (A.filter D'.Uses).card ≤ (N + 1) / 2 + 1 := hu2 _ hAu_p hAu_sub
      simp only [g, hy1eq, ite_false, ite_true]
      omega
    · have hused : (A.filter D'.Uses).card ≤ 1 := hgen y hy hy1eq hy2eq _ hAu_p hAu_sub
      have hR0 : (Res ∩ lifts (2 * k + 1) (p ^ a) y).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp (hother y hy hy1eq hy2eq), card_empty]
      simp only [g, hy1eq, hy2eq, ite_false]
      omega
  have hsum : S.card * (N - 2) ≤ ∑ y ∈ S, (f y).card + ∑ y ∈ S, g y := by
    rw [← sum_add_distrib]
    refine (by rw [smul_eq_mul] : S.card * (N - 2) = S.card • (N - 2)) ▸
      card_nsmul_le_sum S _ (N - 2) hrow
  have hgsum : ∑ y ∈ S, g y ≤ (N + 1) / 2 + 4 := by
    have hsub : S.filter (fun y => y = 1 ∨ y = 2) ⊆ ({1, 2} : Finset ℕ) := fun y hy => by
      rcases (mem_filter.mp hy).2 with rfl | rfl <;> simp
    have hzero : ∑ y ∈ S, g y = ∑ y ∈ S.filter (fun y => y = 1 ∨ y = 2), g y := by
      rw [← sum_filter_add_sum_filter_not S (fun y => y = 1 ∨ y = 2)]
      have : ∑ y ∈ S.filter (fun y => ¬ (y = 1 ∨ y = 2)), g y = 0 :=
        sum_eq_zero fun y hy => by
          have := (mem_filter.mp hy).2
          simp only [g, show y ≠ 1 by omega, show y ≠ 2 by omega, ite_false]
      omega
    rw [hzero]
    refine (sum_le_sum_of_subset hsub).trans ?_
    rw [sum_pair (by norm_num)]
    simp only [g, ite_true, show (2 : ℕ) ≠ 1 by norm_num, ite_false]
    omega
  omega

/-- If `q ∣ m`, `q ∤ y`, and `y ≤ m`, then no lift of `y` is divisible by `q`. -/
theorem not_dvd_of_mem_lifts {m P q y x : ℕ} (hqm : q ∣ m) (hym : y ≤ m) (hqy : ¬ q ∣ y)
    (hx : x ∈ lifts m P y) : ¬ q ∣ x := by
  rcases mem_lifts.mp hx with ⟨d, -, rfl⟩ | ⟨d, hd1, -, rfl⟩
  · intro hd
    have h1 := fwdLift_mod_eq (m := m) (y := y) (c := d) hqm
    rw [Nat.mod_eq_zero_of_dvd hd] at h1
    exact hqy (Nat.dvd_of_mod_eq_zero h1.symm)
  · intro hd
    unfold bwdLift at hd
    have hcm : y ≤ d * m := hym.trans (Nat.le_mul_of_pos_left m (by omega))
    have hsum : q ∣ (d * m - y) + y := by
      rw [Nat.sub_add_cancel hcm]; exact hqm.mul_left d
    exact hqy ((Nat.dvd_add_right hd).mp hsum)

/-- Asymmetric case `q ^ b < p ^ a`: `INTRO(p ^ a)` on `D(q ^ b)^holes`, followed by two-residue
class-by-class hole filling. -/
theorem pbase_holes_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (ha : 2 ≤ a) (hb : 2 ≤ b) (hlt : q ^ b < p ^ a)
    (hnot : p ^ a * q ^ b ∉ EXC_H) : PBase (p ^ a * q ^ b) := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpo : Odd p := odd_of_prime hp hp2
  have hqo : Odd q := odd_of_prime hq hq2
  have hQo : Odd (q ^ b) := hqo.pow
  have hPo : Odd (p ^ a) := hpo.pow
  obtain ⟨k, hkQ⟩ := hQo
  have hQ_ge9 : 9 ≤ q ^ b := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
      _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb
  have hk4 : 4 ≤ k := by omega
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hmk : (2 * k + 1 - 1) / 2 = k := by omega
  set N := p ^ (a - 1) with hNdef
  set M := q ^ (b - 1) with hMdef
  have hNo : Odd N := hpo.pow
  have hMo : Odd M := hqo.pow
  have hPeq : p ^ a = p * N := pow_eq_mul_pow_pred (by omega)
  have hQeq : q ^ b = q * M := pow_eq_mul_pow_pred (by omega)
  have hqm : q ∣ 2 * k + 1 := by rw [← hkQ]; exact dvd_pow_self q (by omega)
  have hpm : ¬ p ∣ 2 * k + 1 := by
    rw [← hkQ]; exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  have hcond := holes_numeric hp hq hp2 hq2 hpq ha hb hlt hnot
  have hN11 : 11 ≤ N := hcond.1
  have hP33 : 33 ≤ p ^ a := by
    rw [hPeq]; exact (by norm_num : 33 ≤ 3 * 11).trans (Nat.mul_le_mul hp3 hN11)
  have h3 : p ^ a ≠ 3 := by omega
  have h5 : p ^ a ≠ 5 := by omega
  have h7 : p ^ a ≠ 7 := by omega
  have h9 : p ^ a ≠ 9 := by omega
  have hK : N + 4 ≤ (p ^ a - 1) / 2 := L3_K_ge hp hp2 (by omega) h3 h5 h7 h9
  -- Base `D0 = D(Q)^holes`
  let D0 : PDecomp (2 * k + 1) (fun y => q ∣ y) :=
    { ι := Empty
      blk := Empty.elim
      good := fun i => i.elim
      cov := fun _ _ hx hnq => absurd (by
        rw [← hkQ]
        exact Nat.Coprime.pow_right b
          (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq))) hx
      disj := fun i => i.elim }
  have hD0_not : ∀ y, ¬ D0.Uses y := fun _ ⟨i, _, _⟩ => i.elim
  -- Anchor `(1, 2)` and spare `v = 4` (for `q = 3`) or `v = 3` (for `q ≥ 5`)
  have hfold2 : fold (2 * k + 1) (2 * 1) = 2 := fold_eq_self (by omega)
  set v : ℕ := if q = 3 then 4 else 3 with hvdef
  have hv1 : 1 ≤ v := by simp only [hvdef]; split_ifs <;> omega
  have hvk : v ≤ k := by
    simp only [hvdef]
    split_ifs with hq3eq
    · omega
    · have hq5 : 5 ≤ q := by
        have : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
        omega
      have : 25 ≤ 2 * k + 1 := by
        rw [← hkQ]
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq5 2
          _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb
      omega
  have hv_ne1 : v ≠ 1 := by simp only [hvdef]; split_ifs <;> omega
  have hv_ne2 : v ≠ 2 := by simp only [hvdef]; split_ifs <;> omega
  have hqv : ¬ q ∣ v := by
    simp only [hvdef]
    split_ifs with hq3eq
    · subst hq3eq; norm_num
    · intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
  have hvcop : Nat.Coprime v (2 * k + 1) := by
    rw [← hkQ]
    exact Nat.Coprime.pow_right b (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqv))
  have hvP : ¬ p ^ a ∣ v := fun hd => by
    have : v ≤ 4 := by simp only [hvdef]; split_ifs <;> omega
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hcopPQ : Nat.Coprime (p ^ a) (2 * k + 1) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  -- M-block on row `v`
  obtain ⟨BM, Sf, Sb, hBM⟩ := exists_mBlockP_of_odd_ge_11 (2 * k + 1) (p ^ a) v hm hPo
    (by omega) hcopPQ hv1 (by omega) hvcop hvP
  -- Reserved anchor pair `R = {a1, a2}`
  obtain ⟨hA1, hA2, hpA1, hpA2, -, -, hAne⟩ := persist_anchor (m := 2 * k + 1) (e := a) hm
    (by omega) hp hp2 hpm (by omega) (by omega) (u := 1) le_rfl (by omega)
    (Nat.coprime_one_left _)
  rw [hfold2] at hA2
  set a1 := anchorLift (2 * k + 1) p 1 with ha1
  set a2 := fold (p ^ a * (2 * k + 1)) (2 * a1) with ha2
  set R : Finset ℕ := {a1, a2} with hR
  have hRp : ∀ z ∈ R, ¬ p ∣ z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hpA1
    · rw [mem_singleton.mp hz]; exact hpA2
  have hR2 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts (2 * k + 1) (p ^ a) (fold (2 * k + 1) (2 * 1)) →
      z' ∈ lifts (2 * k + 1) (p ^ a) (fold (2 * k + 1) (2 * 1)) → z = z' := by
    rw [hfold2]
    have hnot12 : a1 ∉ lifts (2 * k + 1) (p ^ a) 2 := fun h =>
      ne_of_mem_lifts hm le_rfl (by omega) (by norm_num) (by omega) (by norm_num) hA1 h rfl
    intro z hz z' hz' h h'
    rcases mem_insert.mp hz with rfl | hz
    · exact absurd h hnot12
    rcases mem_insert.mp hz' with rfl | hz'
    · exact absurd h' hnot12
    rw [mem_singleton.mp hz, mem_singleton.mp hz']
  -- Run `INTRO(P)` unconditionally on `D0`
  obtain ⟨D', hfreeR, hu1_tot, hu2_tot, hgen_all⟩ := introP_unconditional D0 (by omega) hp hp2
    (by omega) hpm h3 h5 h7 h9 (u := 1) (v := v) le_rfl (by omega) (Nat.coprime_one_left _)
    (hD0_not 1) (hD0_not _) hv1 hvk (hD0_not v) hv_ne1 (by rw [hfold2]; exact hv_ne2)
    card_le_two hRp hR2 hBM
  rw [hfold2] at hfreeR hu2_tot hgen_all
  have ha1_free : ¬ D'.Uses a1 := hfreeR a1 (mem_insert_self _ _) (Or.inl hA1)
  have ha2_free : ¬ D'.Uses a2 :=
    hfreeR a2 (mem_insert_of_mem (mem_singleton_self _)) (Or.inr hA2)
  -- Reserve two consecutive free spares `s1, s2` on row `1`
  set Bad := (lifts (2 * k + 1) (p ^ a) 1).filter D'.Uses ∪ {a1} with hBad
  have hBc : Bad.card < (p ^ a - 1) / 2 := by
    have hb1 := hu1_tot _ (fun z hz => (mem_filter.mp hz).2) (filter_subset _ _)
    have hb2 := card_union_le ((lifts (2 * k + 1) (p ^ a) 1).filter D'.Uses) {a1}
    rw [card_singleton, ← hBad] at hb2
    obtain ⟨n, hn⟩ := hNo
    rw [← hNdef, hn] at hb1
    rw [hn] at hK
    omega
  obtain ⟨o, c0, hv0, hv1', hb0, hb1⟩ := exists_consec_free hm (y := 1) le_rfl (by omega) Bad hBc
  set s1 := liftO (2 * k + 1) 1 o c0 with hs1def
  set s2 := liftO (2 * k + 1) 1 o (c0 + 1) with hs2def
  have hs1_mem : s1 ∈ lifts (2 * k + 1) (p ^ a) 1 := liftO_mem_lifts hv0
  have hs2_mem : s2 ∈ lifts (2 * k + 1) (p ^ a) 1 := liftO_mem_lifts hv1'
  have hs_succ : s2 = s1 + (2 * k + 1) := liftO_succ hm (y := 1) (by omega) hv0.2
  have hs1_free : ¬ D'.Uses s1 := fun h => hb0 (mem_union_left _ (mem_filter.mpr ⟨hs1_mem, h⟩))
  have hs2_free : ¬ D'.Uses s2 := fun h => hb1 (mem_union_left _ (mem_filter.mpr ⟨hs2_mem, h⟩))
  have hs1_ne1 : s1 ≠ a1 := fun h => hb0 (mem_union_right _ (mem_singleton.mpr h))
  have hs2_ne1 : s2 ≠ a1 := fun h => hb1 (mem_union_right _ (mem_singleton.mpr h))
  have hs1_ne2 : s1 ≠ a2 :=
    ne_of_mem_lifts hm le_rfl (by omega) (by norm_num) (by omega) (by norm_num) hs1_mem hA2
  have hs2_ne2 : s2 ≠ a2 :=
    ne_of_mem_lifts hm le_rfl (by omega) (by norm_num) (by omega) (by norm_num) hs2_mem hA2
  set Res : Finset ℕ := {a1, a2, s1, s2} with hResdef
  have hRes1 : (Res ∩ lifts (2 * k + 1) (p ^ a) 1).card ≤ 3 := by
    have hsub : Res ∩ lifts (2 * k + 1) (p ^ a) 1 ⊆ ({a1, s1, s2} : Finset ℕ) := by
      intro z hz
      obtain ⟨hzR, hzl⟩ := mem_inter.mp hz
      have ha2not : a2 ∉ lifts (2 * k + 1) (p ^ a) 1 := fun h =>
        ne_of_mem_lifts hm (by norm_num) (by omega) le_rfl (by omega) (by norm_num) hA2 h rfl
      simp only [hResdef, mem_insert, mem_singleton] at hzR ⊢
      rcases hzR with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hzl ha2not
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    exact (card_le_card hsub).trans (by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two) 1))
  have hRes2 : (Res ∩ lifts (2 * k + 1) (p ^ a) 2).card ≤ 1 := by
    have hsub : Res ∩ lifts (2 * k + 1) (p ^ a) 2 ⊆ ({a2} : Finset ℕ) := by
      intro z hz
      obtain ⟨hzR, hzl⟩ := mem_inter.mp hz
      have hdis12 : Disjoint (lifts (2 * k + 1) (p ^ a) 1) (lifts (2 * k + 1) (p ^ a) 2) :=
        disjoint_lifts hm le_rfl (by omega) (by norm_num) (by omega) (by norm_num)
      simp only [hResdef, mem_insert, mem_singleton] at hzR ⊢
      rcases hzR with rfl | rfl | rfl | rfl
      · exact absurd hzl (disjoint_left.mp hdis12 hA1)
      · rfl
      · exact absurd hzl (disjoint_left.mp hdis12 hs1_mem)
      · exact absurd hzl (disjoint_left.mp hdis12 hs2_mem)
    exact (card_le_card hsub).trans (by rw [card_singleton])
  have hRes_other : ∀ y, 1 ≤ y → y ≤ k → y ≠ 1 → y ≠ 2 →
      Disjoint Res (lifts (2 * k + 1) (p ^ a) y) := by
    intro y hy1 hyk hne1 hne2
    refine disjoint_left.mpr fun z hzR hzl => ?_
    simp only [hResdef, mem_insert, mem_singleton] at hzR
    rcases hzR with rfl | rfl | rfl | rfl
    · exact ne_of_mem_lifts hm le_rfl (by omega) hy1 (by omega) hne1.symm hA1 hzl rfl
    · exact ne_of_mem_lifts hm (by norm_num) (by omega) hy1 (by omega) hne2.symm hA2 hzl rfl
    · exact ne_of_mem_lifts hm le_rfl (by omega) hy1 (by omega) hne1.symm hs1_mem hzl rfl
    · exact ne_of_mem_lifts hm le_rfl (by omega) hy1 (by omega) hne1.symm hs2_mem hzl rfl
  -- Bound non-`p`-divisible used lifts on rows `1` and `2`
  have hu1_np : ∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z ∧ ¬ p ∣ z) →
      s ⊆ lifts (2 * k + 1) (p ^ a) 1 → s.card ≤ 1 := by
    intro s hs hsub
    have := card_used_not_dvd D' hp hp2 (by omega) hpm le_rfl (by omega) hu1_tot s hs hsub
    obtain ⟨n, hn⟩ := hNo
    rw [← hNdef, hn] at this; omega
  have hu2_np : ∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z ∧ ¬ p ∣ z) →
      s ⊆ lifts (2 * k + 1) (p ^ a) 2 → s.card ≤ (N + 1) / 2 + 1 := by
    intro s hs hsub
    have := card_used_not_dvd D' hp hp2 (by omega) hpm (by norm_num) (by omega) hu2_tot s hs hsub
    obtain ⟨n, hn⟩ := hNo
    rw [← hNdef, hn] at this
    rw [hn]; omega
  -- Supply row sets `Wrows` and `ABrows`
  set Wrows := (Icc 1 k).filter (fun y => ¬ q ∣ y ∧ y ≠ v) with hWrows
  set ABrows := Wrows.filter (fun y => y % q = 1 ∨ y % q = q - 1) with hABrows
  have hWrows_card : Wrows.card = k - (M - 1) / 2 - 1 := by
    have hHcard : ((Icc 1 k).filter (q ∣ ·)).card = (M - 1) / 2 := by
      have := card_holeRows hq hq2 (by omega : 1 ≤ b)
      rwa [hkQ, hmk] at this
    set Urows := (Icc 1 k).filter (fun y => ¬ q ∣ y) with hUrows
    have hUcard : Urows.card = k - (M - 1) / 2 := by
      have hsp := card_filter_add_card_filter_not (s := Icc 1 k) (q ∣ ·)
      rw [Nat.card_Icc, hHcard, ← hUrows] at hsp
      omega
    have hvU : v ∈ Urows := mem_filter.mpr ⟨mem_Icc.mpr ⟨hv1, hvk⟩, hqv⟩
    have hWeq : Wrows = Urows.erase v := by
      ext y; simp only [hWrows, Urows, mem_erase, mem_filter]; tauto
    rw [hWeq, card_erase_of_mem hvU, hUcard]
  have hABrows_card : M - 1 ≤ ABrows.card := by
    set PM := (Icc 1 k).filter (fun y => y % q = 1 ∨ y % q = q - 1)
    have hPM : M ≤ PM.card := by
      have := card_rows_pm_one hq3 hMo
      rwa [← hQeq, hkQ, hmk] at this
    have hsub : PM.erase v ⊆ ABrows := by
      intro y hy
      obtain ⟨hne, hyPM⟩ := mem_erase.mp hy
      obtain ⟨hyI, hyr⟩ := mem_filter.mp hyPM
      have hqy : ¬ q ∣ y := fun hd => by
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hyI, hqy, hne⟩, hyr⟩
    have hc := card_le_card hsub
    have hce : PM.card - 1 ≤ (PM.erase v).card := by
      by_cases hv : v ∈ PM
      · rw [card_erase_of_mem hv]
      · rw [erase_eq_of_notMem hv]; omega
    omega
  -- Class-by-class tiling for `t ∈ List.Ico 1 p`
  set L := (p ^ a * (2 * k + 1) - 1) / 2 with hLdef
  set c := L / (q * p ^ 2) + 1 with hcdef
  set cW := L / p ^ 2 + 1 with hcWdef
  have hcop_qp2 : Nat.Coprime q (p ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr
      (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm))
  have htiling : ∀ t, 1 ≤ t → t < p →
      ∃ Lt : List (Finset ℕ), Lt.Pairwise Disjoint ∧
        (∀ S ∈ Lt, S.card = p ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ L ∧ x % p = t ∧ ¬ D'.Uses x ∧ x ∉ Res) ∧
          ¬ q ∣ ∑ x ∈ S, x ∧ ¬ p ^ 2 ∣ ∑ x ∈ S, x) ∧
        ∀ x ∈ holesH D' q p t, ∃ S ∈ Lt, x ∈ S := by
    intro t ht1 ht
    set Ht := holesH D' q p t with hHt
    set Wt := (supplyU D' (2 * k + 1) (p ^ a) p t Wrows) \ Res with hWt
    set At := Wt.filter (· % q = 1) with hAt
    set Bt := Wt.filter (· % q = q - 1) with hBt
    have hW_mem : ∀ x ∈ Wt, 1 ≤ x ∧ x ≤ L ∧ x % p = t ∧ ¬ D'.Uses x ∧ x ∉ Res ∧ ¬ q ∣ x := by
      intro x hx
      obtain ⟨hxU, hxr⟩ := mem_sdiff.mp hx
      obtain ⟨y, hyW, hxl, hxt, hnu⟩ := mem_supplyU.mp hxU
      obtain ⟨hyI, hqy, -⟩ := mem_filter.mp hyW
      obtain ⟨hy1, hyk⟩ := mem_Icc.mp hyI
      obtain ⟨hx1, hxL⟩ := mem_Icc_of_mem_lifts hm hPo hy1 (by omega) hxl
      have hqx : ¬ q ∣ x := not_dvd_of_mem_lifts hqm (by omega) hqy hxl
      exact ⟨hx1, hxL, hxt, hnu, hxr, hqx⟩
    have hH_mem : ∀ x ∈ Ht, 1 ≤ x ∧ x ≤ L ∧ x % p = t ∧ ¬ D'.Uses x ∧ x ∉ Res ∧ q ∣ x := by
      intro x hx
      obtain ⟨hxI, hqx, hxt, hnu⟩ := mem_holesH.mp hx
      obtain ⟨hx1, hxL⟩ := mem_Icc.mp hxI
      have hxRes : x ∉ Res := by
        intro hxr
        have hnotq : ∀ y, 1 ≤ y → y ≤ 2 → ¬ q ∣ y := fun y h1 h2 hd => by
          have := Nat.le_of_dvd (by omega) hd; omega
        simp only [hResdef, mem_insert, mem_singleton] at hxr
        rcases hxr with rfl | rfl | rfl | rfl
        · exact not_dvd_of_mem_lifts hqm (by omega) (hnotq 1 le_rfl (by omega)) hA1 hqx
        · exact not_dvd_of_mem_lifts hqm (by omega) (hnotq 2 (by omega) le_rfl) hA2 hqx
        · exact not_dvd_of_mem_lifts hqm (by omega) (hnotq 1 le_rfl (by omega)) hs1_mem hqx
        · exact not_dvd_of_mem_lifts hqm (by omega) (hnotq 1 le_rfl (by omega)) hs2_mem hqx
      exact ⟨hx1, hxL, hxt, hnu, hxRes, hqx⟩
    have hcW_bd : ∀ r, (Wt.filter (· % (p ^ 2) = r)).card ≤ cW := fun r =>
      card_le_of_mod_eq fun x hx => ⟨(hW_mem x (mem_filter.mp hx).1).2.1, (mem_filter.mp hx).2⟩
    have hcA_bd : ∀ r, (At.filter (· % (p ^ 2) = r)).card ≤ c := fun r =>
      card_le_of_mod_eq_coprime hcop_qp2 fun x hx =>
        ⟨(hW_mem x (mem_filter.mp (mem_filter.mp hx).1).1).2.1,
         (mem_filter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
    have hcB_bd : ∀ r, (Bt.filter (· % (p ^ 2) = r)).card ≤ c := fun r =>
      card_le_of_mod_eq_coprime hcop_qp2 fun x hx =>
        ⟨(hW_mem x (mem_filter.mp (mem_filter.mp hx).1).1).2.1,
         (mem_filter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
    -- `1 ≤ At.card` and `1 ≤ Bt.card` from row `1`
    have h1W : 1 ∈ Wrows := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩,
      fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega, hv_ne1.symm⟩
    have hnp_t : ∀ x, x % p = t → ¬ p ∣ x := fun x hx hd => by
      have := Nat.mod_eq_zero_of_dvd hd; omega
    have hA1 : 1 ≤ At.card := by
      set F1 := (fwdLifts (2 * k + 1) (p ^ a) 1).filter (· % p = t)
      have hF1c : (N - 1) / 2 ≤ F1.card := (card_fwd_cls hp hp2 (by omega) hpm hm ht).1
      have hsubA : (F1.filter (fun x => ¬ D'.Uses x)) \ (Res ∩ lifts (2 * k + 1) (p ^ a) 1) ⊆
          At := by
        intro x hx
        obtain ⟨hxF, hxr⟩ := mem_sdiff.mp hx
        obtain ⟨hx1, hnu⟩ := mem_filter.mp hxF
        obtain ⟨hxf, hxt⟩ := mem_filter.mp hx1
        have hxl : x ∈ lifts (2 * k + 1) (p ^ a) 1 := by
          rw [lifts_eq_union]; exact mem_union_left _ hxf
        obtain ⟨d, -, rfl⟩ := mem_image.mp hxf
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_supplyU.mpr ⟨1, h1W, hxl, hxt, hnu⟩,
          fun hR => hxr (mem_inter.mpr ⟨hR, hxl⟩)⟩, ?_⟩
        rw [fwdLift_mod_eq hqm, Nat.mod_eq_of_lt (by omega)]
      have hused : (F1.filter D'.Uses).card ≤ 1 := hu1_np _
        (fun z hz => ⟨(mem_filter.mp hz).2, hnp_t z (mem_filter.mp (mem_filter.mp hz).1).2⟩)
        (fun z hz => by
          rw [lifts_eq_union]; exact mem_union_left _ (mem_filter.mp (mem_filter.mp hz).1).1)
      have hsp := card_filter_add_card_filter_not (s := F1) D'.Uses
      have hle := card_le_card hsubA
      have hsd := card_sdiff_add_card_inter (F1.filter (fun x => ¬ D'.Uses x))
        (Res ∩ lifts (2 * k + 1) (p ^ a) 1)
      have hin := card_le_card (inter_subset_right (s₁ := F1.filter (fun x => ¬ D'.Uses x))
        (s₂ := Res ∩ lifts (2 * k + 1) (p ^ a) 1))
      omega
    have hB1 : 1 ≤ Bt.card := by
      set B1 := (bwdLifts (2 * k + 1) (p ^ a) 1).filter (· % p = t)
      have hB1c : (N - 1) / 2 ≤ B1.card :=
        (card_bwd_cls hp hp2 (by omega) hpm hm le_rfl (by omega) ht).1
      have hsubB : (B1.filter (fun x => ¬ D'.Uses x)) \ (Res ∩ lifts (2 * k + 1) (p ^ a) 1) ⊆
          Bt := by
        intro x hx
        obtain ⟨hxB, hxr⟩ := mem_sdiff.mp hx
        obtain ⟨hx1, hnu⟩ := mem_filter.mp hxB
        obtain ⟨hxb, hxt⟩ := mem_filter.mp hx1
        have hxl : x ∈ lifts (2 * k + 1) (p ^ a) 1 := by
          rw [lifts_eq_union]; exact mem_union_right _ hxb
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hxb
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_supplyU.mpr ⟨1, h1W, hxl, hxt, hnu⟩,
          fun hR => hxr (mem_inter.mpr ⟨hR, hxl⟩)⟩, ?_⟩
        exact bwdLift_mod_one hq3 hqm (mem_Icc.mp hd).1 (by omega) (Nat.mod_eq_of_lt (by omega))
      have hused : (B1.filter D'.Uses).card ≤ 1 := hu1_np _
        (fun z hz => ⟨(mem_filter.mp hz).2, hnp_t z (mem_filter.mp (mem_filter.mp hz).1).2⟩)
        (fun z hz => by
          rw [lifts_eq_union]; exact mem_union_right _ (mem_filter.mp (mem_filter.mp hz).1).1)
      have hsp := card_filter_add_card_filter_not (s := B1) D'.Uses
      have hle := card_le_card hsubB
      have hsd := card_sdiff_add_card_inter (B1.filter (fun x => ¬ D'.Uses x))
        (Res ∩ lifts (2 * k + 1) (p ^ a) 1)
      have hin := card_le_card (inter_subset_right (s₁ := B1.filter (fun x => ¬ D'.Uses x))
        (s₂ := Res ∩ lifts (2 * k + 1) (p ^ a) 1))
      omega
    -- Supply lower bounds on `Wt` and `At ∪ Bt`
    have hW_low := card_supply_sdiff_res D' hp hp2 (by omega) hpm ht1 ht (Res := Res) (S := Wrows)
      (fun y hy => mem_Icc.mp (mem_filter.mp hy).1) hRes1 hRes2
      (fun y hy => hRes_other y (mem_Icc.mp (mem_filter.mp hy).1).1
        (mem_Icc.mp (mem_filter.mp hy).1).2)
      hu1_np hu2_np (fun y hy hy1 hy2 =>
        (hgen_all y (mem_Icc.mp (mem_filter.mp hy).1).1 (mem_Icc.mp (mem_filter.mp hy).1).2
          hy1 hy2 (mem_filter.mp hy).2.2 (hD0_not y)).2.2)
    have hAB_low := card_supply_sdiff_res D' hp hp2 (by omega) hpm ht1 ht (Res := Res)
      (S := ABrows)
      (fun y hy => mem_Icc.mp (mem_filter.mp (mem_filter.mp hy).1).1) hRes1 hRes2
      (fun y hy => hRes_other y (mem_Icc.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
        (mem_Icc.mp (mem_filter.mp (mem_filter.mp hy).1).1).2)
      hu1_np hu2_np (fun y hy hy1 hy2 =>
        (hgen_all y (mem_Icc.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
          (mem_Icc.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
          hy1 hy2 (mem_filter.mp (mem_filter.mp hy).1).2.2 (hD0_not y)).2.2)
    have hAB_sub : (supplyU D' (2 * k + 1) (p ^ a) p t ABrows) \ Res ⊆ At ∪ Bt := by
      intro x hx
      obtain ⟨hxU, hxr⟩ := mem_sdiff.mp hx
      obtain ⟨y, hyAB, hxl, hxt, hnu⟩ := mem_supplyU.mp hxU
      obtain ⟨hyW, hyr⟩ := mem_filter.mp hyAB
      have hyk := (mem_Icc.mp (mem_filter.mp hyW).1).2
      have hxW : x ∈ Wt := mem_sdiff.mpr ⟨mem_supplyU.mpr ⟨y, hyW, hxl, hxt, hnu⟩, hxr⟩
      rcases mem_lifts.mp hxl with ⟨d, -, rfl⟩ | ⟨d, hd1, -, rfl⟩
      · have hm1 := fwdLift_mod_eq (m := 2 * k + 1) (y := y) (c := d) hqm
        rcases hyr with hr | hr
        · exact mem_union_left _ (mem_filter.mpr ⟨hxW, hm1.trans hr⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hxW, hm1.trans hr⟩)
      · rcases hyr with hr | hr
        · exact mem_union_right _ (mem_filter.mpr ⟨hxW, bwdLift_mod_one hq3 hqm hd1 (by omega) hr⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hxW, bwdLift_mod_pred hq3 hqm hd1 (by omega) hr⟩)
    have hAB_disj : Disjoint At Bt := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hAB_card : (M - 1) * (N - 2) ≤ At.card + Bt.card + ((N + 1) / 2 + 4) := by
      have h1 : (M - 1) * (N - 2) ≤ ABrows.card * (N - 2) := Nat.mul_le_mul_right _ hABrows_card
      have h2 := card_le_card hAB_sub
      rw [card_union_of_disjoint hAB_disj] at h2
      rw [← hNdef] at hAB_low
      omega
    -- Hole count bound
    have hH_card : Ht.card ≤ (M - 1) / 2 * (N + 1) + ((p ^ a - 1) / 2 + p) / p := by
      have h1 := card_holesH D' hp hp2 (by omega) hpm hqm ht
      have h2 : ((Icc 1 k).filter (q ∣ ·)).card = (M - 1) / 2 := by
        have := card_holeRows hq hq2 (by omega : 1 ≤ b)
        rwa [hkQ, hmk] at this
      rwa [h2] at h1
    have hH_div : Ht.card / (p - 1) ≤
        ((M - 1) / 2 * (N + 1) + ((p * N - 1) / 2 + p) / p) / (p - 1) := by
      rw [← hPeq]; exact Nat.div_le_div_right hH_card
    -- Translate `hcond` to exact `L, c, cW, k`
    have hPQ_eq : p * N * (q * M) = p ^ a * (2 * k + 1) := by rw [← hPeq, ← hQeq, hkQ]
    have hqM_k : (q * M - 1) / 2 = k := by rw [← hQeq, hkQ, hmk]
    obtain ⟨-, hc2, hc3, hc4⟩ := hcond
    rw [← hNdef, ← hMdef] at hc2 hc3 hc4
    rw [hPQ_eq, ← hLdef] at hc2 hc3 hc4
    rw [hqM_k] at hc4
    rw [← hNdef, ← hWt, hWrows_card] at hW_low
    have hW_cond : p - 1 + Ht.card / (p - 1) + cW ≤ Wt.card := by
      rw [hcWdef]; omega
    have hAB_1 : p + c ≤ At.card + Bt.card := by
      rw [hcdef]; omega
    have hAB_2 : 2 * c + 3 ≤ At.card + Bt.card := by
      rw [hcdef]; omega
    obtain ⟨Lt, hLpw, hLS, hLcov⟩ := exists_class_tiling_two hp3 hq3
      (fun x hx => (hH_mem x hx).2.2.2.2.2) (fun x hx => (hW_mem x hx).2.2.2.2.2)
      hcW_bd hW_cond (filter_subset _ _) (filter_subset _ _)
      (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2)
      hcA_bd hcB_bd hA1 hB1 hAB_1 hAB_2
    refine ⟨Lt, hLpw, fun S hS => ?_, hLcov⟩
    obtain ⟨hSc, hSsub, hSq, hSp⟩ := hLS S hS
    refine ⟨hSc, fun x hx => ?_, hSq, hSp⟩
    rcases mem_union.mp (hSsub hx) with hxH | hxW
    · exact ⟨(hH_mem x hxH).1, (hH_mem x hxH).2.1, (hH_mem x hxH).2.2.1,
        (hH_mem x hxH).2.2.2.1, (hH_mem x hxH).2.2.2.2.1⟩
    · exact ⟨(hW_mem x hxW).1, (hW_mem x hxW).2.1, (hW_mem x hxW).2.2.1,
        (hW_mem x hxW).2.2.2.1, (hW_mem x hxW).2.2.2.2.1⟩
  -- Assemble across all `t ∈ List.Ico 1 p`
  choose Lfn hLfn_pw hLfn_S hLfn_cov using fun t : {t : ℕ // 1 ≤ t ∧ t < p} =>
    htiling t.1 t.2.1 t.2.2
  let clsList : List {t : ℕ // 1 ≤ t ∧ t < p} :=
    (Ico 1 p).toList.attach.map fun ⟨t, ht⟩ =>
      ⟨t, (mem_Ico.mp (mem_toList.mp ht)).1, (mem_Ico.mp (mem_toList.mp ht)).2⟩
  have hcls_nodup : clsList.Pairwise (fun a b => a.1 ≠ b.1) := by
    rw [List.pairwise_map]
    refine (List.nodup_attach.mpr (nodup_toList _)).imp ?_
    intro ⟨t, ht⟩ ⟨t', ht'⟩ hne heq
    exact hne (Subtype.ext heq)
  let Lall : List (Finset ℕ) := clsList.flatMap Lfn
  have hLall_pw : Lall.Pairwise Disjoint := by
    rw [List.pairwise_flatMap]
    refine ⟨fun t _ => hLfn_pw t, ?_⟩
    refine hcls_nodup.imp fun {t t'} hne S hS S' hS' => ?_
    refine disjoint_left.mpr fun x hxS hxS' => ?_
    have h1 := (hLfn_S t S hS).2.1 x hxS
    have h2 := (hLfn_S t' S' hS').2.1 x hxS'
    exact hne (h1.2.2.1.symm.trans h2.2.2.1)
  have hLall_mem : ∀ S ∈ Lall, ∃ t : {t : ℕ // 1 ≤ t ∧ t < p}, S ∈ Lfn t := fun S hS => by
    obtain ⟨t, -, hSt⟩ := List.mem_flatMap.mp hS
    exact ⟨t, hSt⟩
  have hLall_blk : ∀ S ∈ Lall, ∃ B : Block (p ^ a * (2 * k + 1)), B.Good ∧
      ∀ x, (∃ r, B.step r = x) ↔ x ∈ S := by
    intro S hS
    obtain ⟨t, hSt⟩ := hLall_mem S hS
    obtain ⟨hSc, hSx, hSq, hSp⟩ := hLfn_S t S hSt
    have ht_nd : ¬ p ∣ t.1 := fun hd => by
      have := Nat.le_of_dvd (by have := t.2.1; omega) hd; have := t.2.2; omega
    have hpb : ∃ B : Block (p ^ a * q ^ b), B.Good ∧ ∀ x, (∃ r, B.step r = x) ↔ x ∈ S := by
      obtain ⟨B, -, hBg, hBr⟩ := pBlock_good (a := a) (b := b) (t := t.1) hp hq hpq (by omega)
        hSc (fun x hx => by rw [hkQ]; exact ⟨(hSx x hx).1, (hSx x hx).2.1⟩)
        (fun x hx => by rw [Nat.mod_eq_of_lt t.2.2]; exact (hSx x hx).2.2.1) ht_nd hSq hSp
      exact ⟨B, hBg, hBr⟩
    rwa [hkQ] at hpb
  have hLall_disj : ∀ S ∈ Lall, ∀ x ∈ S, ¬ D'.Uses x := fun S hS x hx => by
    obtain ⟨t, hSt⟩ := hLall_mem S hS
    exact (hLfn_S t S hSt).2.1 x hx |>.2.2.2.1
  have hLall_notRes : ∀ S ∈ Lall, ∀ x ∈ S, x ∉ Res := fun S hS x hx => by
    obtain ⟨t, hSt⟩ := hLall_mem S hS
    exact (hLfn_S t S hSt).2.1 x hx |>.2.2.2.2
  have hLall_cov : ∀ x ∈ Icc 1 ((p ^ a * (2 * k + 1) - 1) / 2),
      ¬ Nat.Coprime x (p ^ a * (2 * k + 1)) → (q ∣ fold (2 * k + 1) x ∧ ¬ p ∣ x) →
      ¬ D'.Uses x → ∃ S ∈ Lall, x ∈ S := by
    intro x hxI _ hHol hnu
    have hqx : q ∣ x := (dvd_fold_iff (by omega) hqm).mp hHol.1
    have hxp : 1 ≤ x % p ∧ x % p < p :=
      ⟨by by_contra h; exact hHol.2 (Nat.dvd_of_mod_eq_zero (by omega)), Nat.mod_lt x hp.pos⟩
    let t : {t : ℕ // 1 ≤ t ∧ t < p} := ⟨x % p, hxp.1, hxp.2⟩
    have ht_mem : t ∈ clsList := by
      refine List.mem_map.mpr ⟨⟨x % p, mem_toList.mpr (mem_Ico.mpr hxp)⟩,
        List.mem_attach _ _, rfl⟩
    have hxH : x ∈ holesH D' q p t.1 := mem_holesH.mpr ⟨hxI, hqx, rfl, hnu⟩
    obtain ⟨S, hSt, hxS⟩ := hLfn_cov t x hxH
    exact ⟨S, List.mem_flatMap.mpr ⟨t, ht_mem, hSt⟩, hxS⟩
  -- Complete the decomposition `D_final` and build `InvP` with `PowSafe`
  obtain ⟨Dfinal, hDfinal⟩ := exists_decomp_of_fill' D' Lall hLall_pw hLall_blk hLall_disj hLall_cov
  have hfr : ∀ y z, 1 ≤ y → y ≤ k → z ∈ lifts (2 * k + 1) (p ^ a) y →
      (Dfinal.IsFree z ↔ ¬ Dfinal.Uses z) := fun y z hy1 hyk hz => by
    obtain ⟨h1, h2⟩ := mem_Icc_of_mem_lifts hm hPo hy1 (by omega) hz
    exact ⟨fun h hu => h.2.2 (Decomp.mem_used.mpr hu),
      fun h => ⟨h1, h2, fun hu => h (Decomp.mem_used.mp hu)⟩⟩
  have hfree_res : ∀ z ∈ Res, ¬ D'.Uses z → ¬ Dfinal.Uses z := fun z hzR hnu hU => by
    rcases (hDfinal z).mp hU with h1 | ⟨S, hS, hzS⟩
    · exact hnu h1
    · exact hLall_notRes S hS z hzS hzR
  have hfu1 : Dfinal.IsFree a1 :=
    (hfr 1 a1 le_rfl (by omega) hA1).mpr (hfree_res a1 (by simp [hResdef]) ha1_free)
  have hfu2 : Dfinal.IsFree a2 :=
    (hfr 2 a2 (by norm_num) (by omega) hA2).mpr (hfree_res a2 (by simp [hResdef]) ha2_free)
  have hfs1 : Dfinal.IsFree s1 :=
    (hfr 1 s1 le_rfl (by omega) hs1_mem).mpr (hfree_res s1 (by simp [hResdef]) hs1_free)
  have hfs2 : Dfinal.IsFree s2 :=
    (hfr 1 s2 le_rfl (by omega) hs2_mem).mpr (hfree_res s2 (by simp [hResdef]) hs2_free)
  have hsafe : SpareSafeP (p ^ a * (2 * k + 1)) s1 (some s2) :=
    spareSafeP_of_sub (m₀ := 2 * k + 1) (δ := 1) le_rfl (by omega) (dvd_mul_left (2 * k + 1) _)
      (by rw [hs_succ, one_mul])
  rw [hkQ]
  exact ⟨mkInvP Dfinal a1 s1 s2 hfu1 hfu2 hAne hfs1 hfs2 hs1_ne1 hs1_ne2 hs2_ne1 hs2_ne2
    (by rw [hs_succ]; omega) hsafe, hsafe⟩

/-- **`Inv_P(p ^ a q ^ b)` with prime-power spare-safety, outside `EXC_H`.** -/
theorem pbase_holes (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (ha : 2 ≤ a) (hb : 2 ≤ b) (hnot : p ^ a * q ^ b ∉ EXC_H) :
    PBase (p ^ a * q ^ b) := by
  have hne : p ^ a ≠ q ^ b := fun h => by
    have hd : p ∣ q ^ b := h ▸ dvd_pow_self p (by omega)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rw [Nat.mul_comm] at hnot ⊢
    exact pbase_holes_lt hq hp hq2 hp2 hpq.symm hb ha hlt hnot
  · exact pbase_holes_lt hp hq hp2 hq2 hpq ha hb hlt hnot

end Close

end AutoMath.OpenDiscovery.AllOdd
