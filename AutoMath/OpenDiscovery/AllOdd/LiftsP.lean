import AutoMath.OpenDiscovery.SquareFree.Copies

/-!
# Lifts of rows from `T_m` to `T_{Pm}` for an arbitrary odd modulus `P`

Let `m ≥ 3` be odd, `P` odd, `K = (P - 1) / 2`, `k = (m - 1) / 2` and `H = (P m - 1) / 2`. The
lifts of a row `y ∈ [1, k]` are the forward lifts `y + c m` (`0 ≤ c ≤ K`) and the backward lifts
`c m - y` (`1 ≤ c ≤ K`); they are `SquareFree.lifts m P y`, whose definition never used the
primality of the modulus. The lifts of the rows `1, …, k` together with the multiples
`m, 2m, …, Km` partition `[1, H]`.

When `P = p ^ a` (`p` an odd prime, `a ≥ 1`, `p ∤ m`) put `N = p ^ (a - 1)`, so that `P = p N`.

## Main results

* `Icc_eq_union`, `disjoint_lifts`, `disjoint_mul_lifts` — the partition of `[1, H]`.
* `card_liftsP`, `coprime_of_mem_liftsP`, `coprime_mul_of_mem_liftsP` — `P` lifts per row; a lift
  is prime to `m` iff its row is, and (for `P = p ^ a`) prime to `P m` iff moreover `p ∤ x`.
* `mapsTo_fold_two_mul_liftsP`, `card_image_fold_two_mul_liftsP`, `dvd_fold_two_mul_iff_of_odd` —
  doubling-and-folding is a bijection from the lifts of `y` onto those of `fold m (2 y)`, and it
  preserves divisibility by every odd divisor of `P m`.
* **Lemma L1** (`card_filter_dvd_lifts_pow`, `L1_split_pow`, `fwd_dvd_iff`, `bwd_dvd_iff`): exactly
  `N` lifts of every row are divisible by `p`, split `(N - 1) / 2`, `(N + 1) / 2` between the two
  orientations, in the index classes `c ≡ ∓ y m⁻¹ (mod p)`. The same count holds for the bad copy
  indices of any block (`L1_block_pow`, with `κ_B = (∑ step) / d`).
* **Lemma L1′** (`L1'_fwd_pow`, `L1'_bwd_pow`): in each orientation, a row has `(N - 1) / 2` or
  `(N + 1) / 2` lifts in every residue class modulo `p`.
* **Lemma L1″** (`L1''_fwd_pow`, `L1''_bwd_pow`): in each orientation, at most
  `⌈(K + 1) / p²⌉ = (K + p²) / p²` lifts of a row lie in any residue class modulo `p²`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### Counting residue classes in an initial segment of `ℕ` -/

/-- The integers `c < q d + e` (`e ≤ d`) with `c ≡ r (mod d)` number `q + [r < e]`. -/
theorem card_filter_mod_eq {d r q e : ℕ} (hr : r < d) (he : e ≤ d) :
    ((range (q * d + e)).filter (fun c => c % d = r)).card = q + if r < e then 1 else 0 := by
  have hd : 0 < d := by omega
  have key : (range (q * d + e)).filter (fun c => c % d = r) =
      (range (q + if r < e then 1 else 0)).image (fun j => r + j * d) := by
    ext c
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hc, hcr⟩
      have hdiv := Nat.div_add_mod' c d
      refine ⟨c / d, ?_, by omega⟩
      rcases lt_trichotomy (c / d) q with hlt | heq | hgt
      · split_ifs <;> omega
      · rw [heq] at hdiv
        split_ifs with h
        · omega
        · omega
      · have := Nat.mul_le_mul_right d (show q + 1 ≤ c / d by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
      rcases lt_or_ge j q with hjq | hjq
      · have := Nat.mul_le_mul_right d (show j + 1 ≤ q by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      · split_ifs at hj with h
        · have : j = q := by omega
          subst this
          omega
        · omega
  rw [key, card_image_of_injective _ (fun a b hab => ?_), card_range]
  exact Nat.eq_of_mul_eq_mul_right hd (by omega)

/-- At most `⌈L / d⌉` integers `c < L` lie in a given class modulo `d`. -/
theorem card_filter_mod_le {d : ℕ} (hd : 0 < d) (r L : ℕ) :
    ((range L).filter (fun c => c % d = r)).card ≤ (L + d - 1) / d := by
  rcases lt_or_ge r d with hr | hr
  · have h := card_filter_mod_eq (q := L / d) hr (Nat.mod_lt L hd).le
    have hL := Nat.div_add_mod' L d
    rw [hL] at h
    rw [h, Nat.le_div_iff_mul_le hd]
    split_ifs
    · rw [Nat.add_mul, one_mul]
      omega
    · rw [add_zero]
      omega
  · rw [filter_false_of_mem (fun c _ => by have := Nat.mod_lt c hd; omega), card_empty]
    exact Nat.zero_le _

/-- Removing `0` from `[0, K]`. -/
theorem card_filter_range_succ (K : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((range (K + 1)).filter Q).card = ((Icc 1 K).filter Q).card + if Q 0 then 1 else 0 := by
  have hr : range (K + 1) = insert 0 (Icc 1 K) := by
    ext c
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hr, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rw [add_zero]

/-- The structure of `K = (p N - 1) / 2` for odd `p`, `N`. -/
theorem half_pN {p N : ℕ} (hp : Odd p) (hN : Odd N) :
    (p * N - 1) / 2 = (N - 1) / 2 * p + (p - 1) / 2 := by
  rw [Nat.mul_comm]
  exact half_mul hN hp

/-- The forward index range `[0, K]` meets a class modulo `p` in `(N - 1) / 2 + [r ≤ (p-1)/2]`
points. -/
theorem card_fwd_class {p N r : ℕ} (hp : Odd p) (hN : Odd N) (hr : r < p) :
    ((range ((p * N - 1) / 2 + 1)).filter (fun c => c % p = r)).card =
      (N - 1) / 2 + if r ≤ (p - 1) / 2 then 1 else 0 := by
  have hp' := Nat.odd_iff.mp hp
  rw [half_pN hp hN, Nat.add_assoc, card_filter_mod_eq hr (by omega)]
  congr 1
  split_ifs <;> omega

/-- The backward index range `[1, K]` meets a class modulo `p` in
`(N - 1) / 2 + [r ≤ (p-1)/2] - [r = 0]` points. -/
theorem card_bwd_class {p N r : ℕ} (hp : Odd p) (hN : Odd N) (hr : r < p) :
    ((Icc 1 ((p * N - 1) / 2)).filter (fun c => c % p = r)).card + (if r = 0 then 1 else 0) =
      (N - 1) / 2 + if r ≤ (p - 1) / 2 then 1 else 0 := by
  rw [← card_fwd_class hp hN hr, card_filter_range_succ, Nat.zero_mod]
  simp only [eq_comm]

/-! ### Residues of lifts -/

section Residues

variable {m p : ℕ}

theorem natCast_eq_iff_mod [NeZero p] (c : ℕ) (z : ZMod p) : (c : ZMod p) = z ↔ c % p = z.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [ZMod.natCast_eq_natCast_iff' c z.val p, Nat.mod_eq_of_lt (ZMod.val_lt z)]

theorem mul_eq_iff_eq_mul_inv (hcop : Nat.Coprime m p) (a b : ZMod p) :
    a * m = b ↔ a = b * (m : ZMod p)⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one m hcop
  constructor
  · rintro rfl
    rw [mul_assoc, h1, mul_one]
  · rintro rfl
    rw [mul_assoc, mul_comm _ (m : ZMod p), h1, mul_one]

/-- `κ + c m ≡ t (mod p)` iff `c ≡ (t - κ) m⁻¹ (mod p)`. -/
theorem fwd_cast_eq_iff [NeZero p] (hcop : Nat.Coprime m p) (κ c : ℕ) (t : ZMod p) :
    ((κ + c * m : ℕ) : ZMod p) = t ↔ c % p = ((t - (κ : ZMod p)) * (m : ZMod p)⁻¹).val := by
  rw [← natCast_eq_iff_mod, ← mul_eq_iff_eq_mul_inv hcop, eq_sub_iff_add_eq']
  push_cast
  exact Iff.rfl

/-- `c m - κ ≡ t (mod p)` iff `c ≡ (t + κ) m⁻¹ (mod p)` (for `κ ≤ c m`). -/
theorem bwd_cast_eq_iff [NeZero p] (hcop : Nat.Coprime m p) {κ c : ℕ} (hκ : κ ≤ c * m)
    (t : ZMod p) :
    ((c * m - κ : ℕ) : ZMod p) = t ↔ c % p = ((t + (κ : ZMod p)) * (m : ZMod p)⁻¹).val := by
  rw [← natCast_eq_iff_mod, ← mul_eq_iff_eq_mul_inv hcop, Nat.cast_sub hκ, sub_eq_iff_eq_add]
  push_cast
  exact Iff.rfl

end Residues

/-! ### The orientation classes of the lifts -/

/-- The forward lifts `y + c m` (`0 ≤ c ≤ K`) of the row `y`. -/
def fwdLifts (m P y : ℕ) : Finset ℕ := (range ((P - 1) / 2 + 1)).image (fwdLift m y)

/-- The backward lifts `c m - y` (`1 ≤ c ≤ K`) of the row `y`. -/
def bwdLifts (m P y : ℕ) : Finset ℕ := (Icc 1 ((P - 1) / 2)).image (bwdLift m y)

/-- Forward copy indices `c ∈ [0, K]` with `p ∣ κ + c m`. -/
def badFwdIdx (m P p κ : ℕ) : Finset ℕ := (range ((P - 1) / 2 + 1)).filter (fun c => p ∣ κ + c * m)

/-- Backward copy indices `c ∈ [1, K]` with `p ∣ c m - κ`. -/
def badBwdIdx (m P p κ : ℕ) : Finset ℕ := (Icc 1 ((P - 1) / 2)).filter (fun c => p ∣ c * m - κ)

variable {m P p N y κ : ℕ}

theorem lifts_eq_union (m P y : ℕ) : lifts m P y = fwdLifts m P y ∪ bwdLifts m P y := rfl

theorem card_filter_fwdLifts (hm0 : 0 < m) (Q : ℕ → Prop) [DecidablePred Q] :
    ((fwdLifts m P y).filter Q).card =
      ((range ((P - 1) / 2 + 1)).filter (fun c => Q (fwdLift m y c))).card := by
  rw [fwdLifts, filter_image, card_image_of_injOn]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_right hm0 (by simp only [fwdLift] at hab; omega)

theorem card_filter_bwdLifts (hy1 : 1 ≤ y) (hym : y ≤ m) (Q : ℕ → Prop) [DecidablePred Q] :
    ((bwdLifts m P y).filter Q).card =
      ((Icc 1 ((P - 1) / 2)).filter (fun c => Q (bwdLift m y c))).card := by
  rw [bwdLifts, filter_image, card_image_of_injOn]
  intro a ha b hb hab
  rw [mem_coe, mem_filter, mem_Icc] at ha hb
  exact (bwdLift_inj hy1 hym hy1 hym ha.1.1 hb.1.1 hab).2

theorem disjoint_fwdLifts_bwdLifts (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    Disjoint (fwdLifts m P y) (bwdLifts m P y) := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [fwdLifts, bwdLifts, mem_image, mem_range, mem_Icc] at hx hx'
  obtain ⟨c₁, -, rfl⟩ := hx
  obtain ⟨c₂, ⟨hc₂, -⟩, h⟩ := hx'
  exact fwdLift_ne_bwdLift hm hyk hy1 hyk hc₂ h.symm

theorem card_filter_dvd_fwdLifts (hm0 : 0 < m) :
    ((fwdLifts m P y).filter (p ∣ ·)).card = (badFwdIdx m P p y).card :=
  card_filter_fwdLifts hm0 _

theorem card_filter_dvd_bwdLifts (hy1 : 1 ≤ y) (hym : y ≤ m) :
    ((bwdLifts m P y).filter (p ∣ ·)).card = (badBwdIdx m P p y).card :=
  card_filter_bwdLifts hy1 hym _

/-! ### General odd `P = p N`: the index counts -/

section General

variable [NeZero p]

/-- **L1 (index form).** For odd `p`, `N` with `p ∤ m` (in the form `gcd (m, p) = 1`) and
`κ ≤ m`, the indices `c` with `p ∣ κ + c m` (`c ∈ [0, K]`) or `p ∣ c m - κ` (`c ∈ [1, K]`) number
`N` in total, split `(N - 1) / 2`, `(N + 1) / 2` between the two orientations. -/
theorem card_badIdx (hp : Odd p) (hN : Odd N) (hcop : Nat.Coprime m p) (hκ : κ ≤ m) :
    (badFwdIdx m (p * N) p κ).card + (badBwdIdx m (p * N) p κ).card = N ∧
      (((badFwdIdx m (p * N) p κ).card = (N - 1) / 2 ∧
          (badBwdIdx m (p * N) p κ).card = (N + 1) / 2) ∨
        ((badFwdIdx m (p * N) p κ).card = (N + 1) / 2 ∧
          (badBwdIdx m (p * N) p κ).card = (N - 1) / 2)) := by
  have hp' := Nat.odd_iff.mp hp
  have hN' := Nat.odd_iff.mp hN
  set z : ZMod p := (κ : ZMod p) * (m : ZMod p)⁻¹ with hz
  have hF : badFwdIdx m (p * N) p κ =
      (range ((p * N - 1) / 2 + 1)).filter (fun c => c % p = (-z).val) := by
    refine filter_congr fun c _ => ?_
    rw [← ZMod.natCast_eq_zero_iff, fwd_cast_eq_iff hcop, zero_sub, neg_mul]
  have hB : badBwdIdx m (p * N) p κ =
      (Icc 1 ((p * N - 1) / 2)).filter (fun c => c % p = z.val) := by
    refine filter_congr fun c hc => ?_
    rw [mem_Icc] at hc
    have hcm : κ ≤ c * m := hκ.trans (by have := Nat.mul_le_mul_right m hc.1; omega)
    rw [← ZMod.natCast_eq_zero_iff, bwd_cast_eq_iff hcop hcm, zero_add]
  have cF := card_fwd_class hp hN (ZMod.val_lt (-z))
  have cB := card_bwd_class hp hN (ZMod.val_lt z)
  rw [← hF] at cF
  rw [← hB] at cB
  by_cases hz0 : z = 0
  · simp only [hz0, neg_zero, ZMod.val_zero, Nat.zero_le, ↓reduceIte] at cF cB
    omega
  · have : NeZero z := ⟨hz0⟩
    have hneg := ZMod.val_neg_of_ne_zero z
    have hzv : z.val ≠ 0 := fun h => hz0 ((ZMod.val_eq_zero z).mp h)
    have hlt := ZMod.val_lt z
    simp only [hzv, ↓reduceIte, add_zero] at cB
    rw [hneg] at cF
    split_ifs at cF cB <;> omega

/-- **L1′ (index form, forward).** For every `t`, the forward indices `c ∈ [0, K]` with
`κ + c m ≡ t (mod p)` number `(N - 1) / 2` or `(N + 1) / 2`. -/
theorem card_fwd_cast (hp : Odd p) (hN : Odd N) (hcop : Nat.Coprime m p) (κ : ℕ) (t : ZMod p) :
    let s := ((range ((p * N - 1) / 2 + 1)).filter
      (fun c => ((κ + c * m : ℕ) : ZMod p) = t)).card
    s = (N - 1) / 2 ∨ s = (N + 1) / 2 := by
  have hN' := Nat.odd_iff.mp hN
  intro s
  have h : s = (N - 1) / 2 +
      if ((t - (κ : ZMod p)) * (m : ZMod p)⁻¹).val ≤ (p - 1) / 2 then 1 else 0 := by
    rw [← card_fwd_class hp hN (ZMod.val_lt _)]
    exact congrArg card (filter_congr fun c _ => fwd_cast_eq_iff hcop κ c t)
  split_ifs at h <;> omega

/-- **L1′ (index form, backward).** For every `t`, the backward indices `c ∈ [1, K]` with
`c m - κ ≡ t (mod p)` number `(N - 1) / 2` or `(N + 1) / 2`. -/
theorem card_bwd_cast (hp : Odd p) (hN : Odd N) (hcop : Nat.Coprime m p) (hκ : κ ≤ m)
    (t : ZMod p) :
    let s := ((Icc 1 ((p * N - 1) / 2)).filter
      (fun c => ((c * m - κ : ℕ) : ZMod p) = t)).card
    s = (N - 1) / 2 ∨ s = (N + 1) / 2 := by
  have hN' := Nat.odd_iff.mp hN
  intro s
  have h := card_bwd_class hp hN (ZMod.val_lt ((t + (κ : ZMod p)) * (m : ZMod p)⁻¹))
  have hs : s = ((Icc 1 ((p * N - 1) / 2)).filter
      (fun c => c % p = ((t + (κ : ZMod p)) * (m : ZMod p)⁻¹).val)).card := by
    refine congrArg card (filter_congr fun c hc => ?_)
    rw [mem_Icc] at hc
    exact bwd_cast_eq_iff hcop (hκ.trans (by have := Nat.mul_le_mul_right m hc.1; omega)) t
  rw [← hs] at h
  split_ifs at h <;> omega

end General

/-- **L1″ (index form, forward).** If `gcd (m, d) = 1`, at most `⌈(K + 1) / d⌉` forward indices
`c ∈ [0, K]` have `κ + c m` in a given class modulo `d`. -/
theorem card_fwd_cast_le {d : ℕ} [NeZero d] (hcop : Nat.Coprime m d) (K κ : ℕ) (t : ZMod d) :
    ((range (K + 1)).filter (fun c => ((κ + c * m : ℕ) : ZMod d) = t)).card ≤ (K + d) / d := by
  have hd := NeZero.pos d
  rw [filter_congr fun c _ => fwd_cast_eq_iff hcop κ c t]
  have := card_filter_mod_le hd ((t - (κ : ZMod d)) * (m : ZMod d)⁻¹).val (K + 1)
  rwa [show K + 1 + d - 1 = K + d by omega] at this

/-- **L1″ (index form, backward).** If `gcd (m, d) = 1` and `κ ≤ m`, at most `⌈(K + 1) / d⌉`
backward indices `c ∈ [1, K]` have `c m - κ` in a given class modulo `d`. -/
theorem card_bwd_cast_le {d : ℕ} [NeZero d] (hcop : Nat.Coprime m d) (hκ : κ ≤ m) (K : ℕ)
    (t : ZMod d) :
    ((Icc 1 K).filter (fun c => ((c * m - κ : ℕ) : ZMod d) = t)).card ≤ (K + d) / d := by
  have hd := NeZero.pos d
  have hsub : (Icc 1 K).filter (fun c => ((c * m - κ : ℕ) : ZMod d) = t) ⊆
      (range (K + 1)).filter (fun c => c % d = ((t + (κ : ZMod d)) * (m : ZMod d)⁻¹).val) := by
    intro c hc
    rw [mem_filter, mem_Icc] at hc
    rw [mem_filter, mem_range]
    refine ⟨by omega, (bwd_cast_eq_iff hcop (hκ.trans ?_) t).mp hc.2⟩
    have := Nat.mul_le_mul_right m hc.1.1
    omega
  have := card_filter_mod_le hd ((t + (κ : ZMod d)) * (m : ZMod d)⁻¹).val (K + 1)
  rw [show K + 1 + d - 1 = K + d by omega] at this
  exact (card_le_card hsub).trans this

/-! ### General odd `P`: partition, coprimality, doubling -/

/-- `P` lifts per row (any odd `P`). -/
theorem card_liftsP (hm : Odd m) (hP : Odd P) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    (lifts m P y).card = P :=
  card_lifts hm hP hy1 hyk

/-- A lift is prime to `m` iff its row is. -/
theorem coprime_of_mem_liftsP (hm : Odd m) (hyk : y ≤ (m - 1) / 2) {x : ℕ}
    (hx : x ∈ lifts m P y) : Nat.Coprime x m ↔ Nat.Coprime y m :=
  coprime_of_mem_lifts hm hyk hx

/-- No lift is a multiple of `m`. -/
theorem not_dvd_of_mem_liftsP (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {x : ℕ}
    (hx : x ∈ lifts m P y) : ¬ m ∣ x := by
  have hm' := Nat.odd_iff.mp hm
  rcases mem_lifts.mp hx with ⟨c, -, rfl⟩ | ⟨c, hc, -, rfl⟩
  · exact not_dvd_fwdLift hy1 (by omega) c
  · exact not_dvd_bwdLift hy1 (by omega) hc

/-- Lifts of distinct rows are distinct. -/
theorem disjoint_lifts (hm : Odd m) {y₁ y₂ : ℕ} (hy₁ : 1 ≤ y₁) (hy₁k : y₁ ≤ (m - 1) / 2)
    (hy₂ : 1 ≤ y₂) (hy₂k : y₂ ≤ (m - 1) / 2) (hne : y₁ ≠ y₂) :
    Disjoint (lifts m P y₁) (lifts m P y₂) := by
  rw [disjoint_left]
  intro x hx hx'
  exact hne ((fold_of_mem_lifts hm hy₁ hy₁k hx).symm.trans (fold_of_mem_lifts hm hy₂ hy₂k hx'))

/-- The multiples `c m` are not lifts. -/
theorem disjoint_mul_lifts (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    Disjoint ((Icc 1 ((P - 1) / 2)).image (· * m)) (lifts m P y) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨c, -, rfl⟩ := mem_image.mp hx
  exact not_dvd_of_mem_liftsP hm hy1 hyk hx' (dvd_mul_left m c)

/-- **Partition.** `[1, H]` is the union of the multiples `c m` (`1 ≤ c ≤ K`) and the lifts of
the rows `1, …, k`. -/
theorem Icc_eq_union (hP : Odd P) (hm : Odd m) :
    Icc 1 ((P * m - 1) / 2) =
      (Icc 1 ((P - 1) / 2)).image (· * m) ∪ (Icc 1 ((m - 1) / 2)).biUnion (lifts m P) := by
  have hm' := Nat.odd_iff.mp hm
  ext x
  simp only [mem_Icc, mem_union, mem_image, mem_biUnion]
  constructor
  · rintro ⟨hx1, hx⟩
    rcases mem_Icc_cases hP hm hx1 hx with ⟨c, hc1, hc, rfl⟩ | ⟨-, h1, h2, hmem⟩
    · exact Or.inl ⟨c, ⟨hc1, hc⟩, rfl⟩
    · exact Or.inr ⟨SquareFree.fold m x, ⟨h1, h2⟩, hmem⟩
  · rintro (⟨c, ⟨hc1, hc⟩, rfl⟩ | ⟨y, ⟨hy1, hyk⟩, hx⟩)
    · rw [half_mul hP hm]
      have := Nat.mul_le_mul_right m hc
      have := Nat.mul_le_mul_right m hc1
      omega
    · exact mem_Icc_of_mem_lifts hm hP hy1 hyk hx

/-- Doubling-and-folding preserves divisibility by every odd divisor `d` of `n`. -/
theorem dvd_fold_two_mul_iff_of_odd {n d x : ℕ} (hn : Odd n) (hd : Odd d) (hdn : d ∣ n)
    (hx : x ≤ (n - 1) / 2) : d ∣ SquareFree.fold n (2 * x) ↔ d ∣ x := by
  have hn' := Nat.odd_iff.mp hn
  have h2 : d ∣ 2 * x ↔ d ∣ x := (Nat.coprime_two_right.mpr hd).dvd_mul_left
  have hf : SquareFree.fold n (2 * x) = min (2 * x) (n - 2 * x) := by
    rw [SquareFree.fold, Nat.mod_eq_of_lt (by omega)]
  rw [hf, ← h2]
  rcases le_total (2 * x) (n - 2 * x) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hpd : d ∣ n - 2 * x + 2 * x := by rw [Nat.sub_add_cancel (by omega)]; exact hdn
    exact ⟨fun hd' => (Nat.dvd_add_right hd').mp hpd, fun hd' => (Nat.dvd_add_left hd').mp hpd⟩

/-- Doubling-and-folding maps the lifts of `y` into those of `fold m (2 y)`, preserving
divisibility by every odd divisor `d` of `P m`. -/
theorem mapsTo_fold_two_mul_liftsP (hP : Odd P) (hm : Odd m) (hy1 : 1 ≤ y)
    (hyk : y ≤ (m - 1) / 2) {d : ℕ} (hd : Odd d) (hdn : d ∣ P * m) {x : ℕ}
    (hx : x ∈ lifts m P y) :
    SquareFree.fold (P * m) (2 * x) ∈ lifts m P (SquareFree.fold m (2 * y)) ∧
      (d ∣ SquareFree.fold (P * m) (2 * x) ↔ d ∣ x) :=
  ⟨mapsTo_fold_two_mul hP hm hy1 hyk hx, dvd_fold_two_mul_iff_of_odd (hP.mul hm) hd hdn
    (mem_Icc_of_mem_lifts hm hP hy1 hyk hx).2⟩

/-- The bijection `lifts m P y → lifts m P (fold m (2 y))` carries the lifts divisible by an odd
divisor `d` of `P m` onto those of the image row. -/
theorem card_image_fold_two_mul_liftsP (hP : Odd P) (hm : Odd m) (hy1 : 1 ≤ y)
    (hyk : y ≤ (m - 1) / 2) {d : ℕ} (hd : Odd d) (hdn : d ∣ P * m) :
    ((lifts m P y).filter (d ∣ ·)).image (fun x => SquareFree.fold (P * m) (2 * x)) =
      (lifts m P (SquareFree.fold m (2 * y))).filter (d ∣ ·) := by
  ext z
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hdx⟩, rfl⟩
    obtain ⟨h1, h2⟩ := mapsTo_fold_two_mul_liftsP hP hm hy1 hyk hd hdn hx
    exact ⟨h1, h2.mpr hdx⟩
  · rintro ⟨hz, hdz⟩
    rw [← image_fold_two_mul_lifts hP hm hy1 hyk, mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, ⟨hx, (mapsTo_fold_two_mul_liftsP hP hm hy1 hyk hd hdn hx).2.mp hdz⟩, rfl⟩

/-! ### Rows: the counting lemmas for `P = p N` -/

section Rows

variable [NeZero p]

/-- **L1 (split), `P = p N`.** -/
theorem L1_split (hp : Odd p) (hN : Odd N) (hcop : Nat.Coprime m p) (hm : Odd m) (hy1 : 1 ≤ y)
    (hyk : y ≤ (m - 1) / 2) :
    (((fwdLifts m (p * N) y).filter (p ∣ ·)).card = (N - 1) / 2 ∧
        ((bwdLifts m (p * N) y).filter (p ∣ ·)).card = (N + 1) / 2) ∨
      (((fwdLifts m (p * N) y).filter (p ∣ ·)).card = (N + 1) / 2 ∧
        ((bwdLifts m (p * N) y).filter (p ∣ ·)).card = (N - 1) / 2) := by
  have hm' := Nat.odd_iff.mp hm
  rw [card_filter_dvd_fwdLifts (by omega), card_filter_dvd_bwdLifts hy1 (by omega)]
  exact (card_badIdx hp hN hcop (by omega)).2

/-- **L1 (total), `P = p N`.** Exactly `N` lifts of each row are divisible by `p`. -/
theorem card_filter_dvd_lifts (hp : Odd p) (hN : Odd N) (hcop : Nat.Coprime m p) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    ((lifts m (p * N) y).filter (p ∣ ·)).card = N := by
  have hm' := Nat.odd_iff.mp hm
  rw [lifts_eq_union, filter_union, card_union_of_disjoint
    (disjoint_filter_filter (disjoint_fwdLifts_bwdLifts hm hy1 hyk)),
    card_filter_dvd_fwdLifts (by omega), card_filter_dvd_bwdLifts hy1 (by omega)]
  exact (card_badIdx hp hN hcop (by omega)).1

end Rows

/-! ### Prime powers `P = p ^ a` -/

section PrimePower

variable {a : ℕ}

theorem pow_eq_mul_pow_pred (ha : 1 ≤ a) : p ^ a = p * p ^ (a - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel ha]

theorem odd_of_prime (hp : p.Prime) (hp2 : p ≠ 2) : Odd p := hp.odd_of_ne_two hp2

theorem coprime_of_prime (hp : p.Prime) (hpm : ¬ p ∣ m) : Nat.Coprime m p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm

/-- The forward lift `y + c m` is divisible by `p` iff `c ≡ -y m⁻¹ (mod p)`. -/
theorem fwd_dvd_iff (hp : p.Prime) (hpm : ¬ p ∣ m) (c : ℕ) :
    p ∣ fwdLift m y c ↔ (c : ZMod p) = -((y : ZMod p) * (m : ZMod p)⁻¹) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [natCast_eq_iff_mod, ← ZMod.natCast_eq_zero_iff, fwdLift,
    fwd_cast_eq_iff (coprime_of_prime hp hpm), zero_sub, neg_mul]

/-- The backward lift `c m - y` (`c ≥ 1`, `y ≤ m`) is divisible by `p` iff `c ≡ y m⁻¹
(mod p)`. -/
theorem bwd_dvd_iff (hp : p.Prime) (hpm : ¬ p ∣ m) (hym : y ≤ m) {c : ℕ} (hc : 1 ≤ c) :
    p ∣ bwdLift m y c ↔ (c : ZMod p) = (y : ZMod p) * (m : ZMod p)⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcm : y ≤ c * m := hym.trans (by have := Nat.mul_le_mul_right m hc; omega)
  rw [natCast_eq_iff_mod, ← ZMod.natCast_eq_zero_iff, bwdLift,
    bwd_cast_eq_iff (coprime_of_prime hp hpm) hcm, zero_add]

/-- **Lemma L1.** For `P = p ^ a` (`p` an odd prime, `a ≥ 1`, `p ∤ m`), exactly
`N = p ^ (a - 1)` lifts of every row are divisible by `p`. -/
theorem card_filter_dvd_lifts_pow (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ m)
    (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    ((lifts m (p ^ a) y).filter (p ∣ ·)).card = p ^ (a - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [pow_eq_mul_pow_pred ha]
  exact card_filter_dvd_lifts (odd_of_prime hp hp2) ((odd_of_prime hp hp2).pow)
    (coprime_of_prime hp hpm) hm hy1 hyk

/-- **Lemma L1 (split).** The `N` lifts divisible by `p` split `(N - 1) / 2`, `(N + 1) / 2`
between the two orientations. -/
theorem L1_split_pow (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    (((fwdLifts m (p ^ a) y).filter (p ∣ ·)).card = (p ^ (a - 1) - 1) / 2 ∧
        ((bwdLifts m (p ^ a) y).filter (p ∣ ·)).card = (p ^ (a - 1) + 1) / 2) ∨
      (((fwdLifts m (p ^ a) y).filter (p ∣ ·)).card = (p ^ (a - 1) + 1) / 2 ∧
        ((bwdLifts m (p ^ a) y).filter (p ∣ ·)).card = (p ^ (a - 1) - 1) / 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [pow_eq_mul_pow_pred ha]
  exact L1_split (odd_of_prime hp hp2) ((odd_of_prime hp hp2).pow) (coprime_of_prime hp hpm) hm
    hy1 hyk

/-- **Lemma L1 for blocks.** For a block `B` of `T_m` with `κ_B = (∑ step) / d`, the bad forward
copy indices (`p ∣ κ_B + c m`) and bad backward copy indices (`p ∣ c m - κ_B`) number
`N = p ^ (a - 1)` in total, split `(N - 1) / 2`, `(N + 1) / 2`. -/
theorem L1_block_pow (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ m) (hm : Odd m)
    {B : Block m} (hB : B.Good) :
    let κ := (∑ r, B.step r) / B.d
    (badFwdIdx m (p ^ a) p κ).card + (badBwdIdx m (p ^ a) p κ).card = p ^ (a - 1) ∧
      (((badFwdIdx m (p ^ a) p κ).card = (p ^ (a - 1) - 1) / 2 ∧
          (badBwdIdx m (p ^ a) p κ).card = (p ^ (a - 1) + 1) / 2) ∨
        ((badFwdIdx m (p ^ a) p κ).card = (p ^ (a - 1) + 1) / 2 ∧
          (badBwdIdx m (p ^ a) p κ).card = (p ^ (a - 1) - 1) / 2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro κ
  rw [pow_eq_mul_pow_pred ha]
  exact card_badIdx (odd_of_prime hp hp2) ((odd_of_prime hp hp2).pow) (coprime_of_prime hp hpm)
    (sum_div_lt hB hm).le

/-- **Lemma L1′ (forward).** For every residue `t` modulo `p`, a row has `(N - 1) / 2` or
`(N + 1) / 2` forward lifts `≡ t (mod p)`. -/
theorem L1'_fwd_pow (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ m) (hm : Odd m)
    (t : ZMod p) :
    let s := ((fwdLifts m (p ^ a) y).filter (fun x : ℕ => (x : ZMod p) = t)).card
    s = (p ^ (a - 1) - 1) / 2 ∨ s = (p ^ (a - 1) + 1) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm' := Nat.odd_iff.mp hm
  intro s
  have hs : s = ((range ((p ^ a - 1) / 2 + 1)).filter
      (fun c => ((y + c * m : ℕ) : ZMod p) = t)).card :=
    card_filter_fwdLifts (by omega) _
  rw [hs, pow_eq_mul_pow_pred ha]
  exact card_fwd_cast (odd_of_prime hp hp2) ((odd_of_prime hp hp2).pow)
    (coprime_of_prime hp hpm) y t

/-- **Lemma L1′ (backward).** For every residue `t` modulo `p`, a row has `(N - 1) / 2` or
`(N + 1) / 2` backward lifts `≡ t (mod p)`. -/
theorem L1'_bwd_pow (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) (t : ZMod p) :
    let s := ((bwdLifts m (p ^ a) y).filter (fun x : ℕ => (x : ZMod p) = t)).card
    s = (p ^ (a - 1) - 1) / 2 ∨ s = (p ^ (a - 1) + 1) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm' := Nat.odd_iff.mp hm
  intro s
  have hs : s = ((Icc 1 ((p ^ a - 1) / 2)).filter
      (fun c => ((c * m - y : ℕ) : ZMod p) = t)).card :=
    card_filter_bwdLifts hy1 (by omega) _
  rw [hs, pow_eq_mul_pow_pred ha]
  exact card_bwd_cast (odd_of_prime hp hp2) ((odd_of_prime hp hp2).pow)
    (coprime_of_prime hp hpm) (by omega) t

/-- **Lemma L1″ (forward).** At most `⌈(K + 1) / p²⌉` forward lifts of a row lie in a given
class modulo `p²`. -/
theorem L1''_fwd_pow (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : Odd m) (t : ZMod (p ^ 2)) :
    ((fwdLifts m (p ^ a) y).filter (fun x : ℕ => (x : ZMod (p ^ 2)) = t)).card ≤
      ((p ^ a - 1) / 2 + p ^ 2) / p ^ 2 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hm' := Nat.odd_iff.mp hm
  rw [card_filter_fwdLifts (by omega)]
  exact card_fwd_cast_le (Nat.Coprime.pow_right 2 (coprime_of_prime hp hpm)) _ y t

/-- **Lemma L1″ (backward).** At most `⌈(K + 1) / p²⌉` backward lifts of a row lie in a given
class modulo `p²`. -/
theorem L1''_bwd_pow (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : Odd m) (hy1 : 1 ≤ y)
    (hyk : y ≤ (m - 1) / 2) (t : ZMod (p ^ 2)) :
    ((bwdLifts m (p ^ a) y).filter (fun x : ℕ => (x : ZMod (p ^ 2)) = t)).card ≤
      ((p ^ a - 1) / 2 + p ^ 2) / p ^ 2 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hm' := Nat.odd_iff.mp hm
  rw [card_filter_bwdLifts hy1 (by omega)]
  exact card_bwd_cast_le (Nat.Coprime.pow_right 2 (coprime_of_prime hp hpm)) (by omega) _ t

/-- The `P - N` lifts not divisible by `p`. -/
theorem card_filter_not_dvd_lifts_pow (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hpm : ¬ p ∣ m) (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    ((lifts m (p ^ a) y).filter (fun x => ¬ p ∣ x)).card = p ^ a - p ^ (a - 1) := by
  have h1 := card_filter_add_card_filter_not (s := lifts m (p ^ a) y) (p ∣ ·)
  rw [card_filter_dvd_lifts_pow hp hp2 ha hpm hm hy1 hyk,
    card_liftsP hm ((odd_of_prime hp hp2).pow) hy1 hyk] at h1
  omega

/-- A lift `x` of a row prime to `m` is prime to `p ^ a m` iff `p ∤ x`. -/
theorem coprime_mul_of_mem_liftsP (hp : p.Prime) (hm : Odd m) (hyk : y ≤ (m - 1) / 2)
    (hcop : Nat.Coprime y m) {x : ℕ} (hx : x ∈ lifts m (p ^ a) y) (ha : 1 ≤ a) :
    Nat.Coprime x (p ^ a * m) ↔ ¬ p ∣ x := by
  constructor
  · intro h hpx
    have h1 : p ∣ Nat.gcd x (p ^ a * m) :=
      Nat.dvd_gcd hpx (Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m)
    rw [h] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro hpx
    exact Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpx)))
      ((coprime_of_mem_lifts hm hyk hx).mpr hcop)

end PrimePower

end AutoMath.OpenDiscovery.AllOdd
