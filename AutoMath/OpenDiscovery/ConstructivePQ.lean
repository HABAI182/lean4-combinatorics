import AutoMath.OpenDiscovery.Constructive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Cyclic Hamilton decompositions of the carousel tournaments `T_{pq}` (`7 ≤ p < q`)

For odd primes `7 ≤ p < q`, write `p = 2m + 1` and `q = 2k + 1` (`3 ≤ m < k`). The arc lengths of
`T_{pq}` are `[1, (p * q - 1) / 2]` where `(p * q - 1) / 2 = p * k + m = m * q + k`, and the
non-unit arc lengths are `p, 2p, …, k * p` together with `q, 2q, …, m * q`.

We cover all non-unit arc lengths by two disjoint good blocks (reusing `Block`,
`exists_decomp_of_blocks`, and the zig-zag walk `ThreeQ.T3` from `Constructive.lean`), giving a
completely elementary, primitive-root-free proof of existence for all primes `7 ≤ p < q`:

* **Large block `qBlockPQ`** (size `q`, coordinates `r ≡ p * x (mod q)`, walk `T3 k`):
  covers `p, 2p, …, k * p`; negative steps `-v` use `negArcL m k v = q - (p * v) % q ∈ [1, q - 1]`;
  the extra `+1` step uses `q + p`; and the extra `+k` step uses `k - m` (`e = false`) or
  `3k - m + 1 = (k - m) + q` (`e = true`), changing the block sum by `q` so one choice is
  coprime to `p`.
* **Small block `pBlockPQ`** (size `p`, coordinates `r ≡ q * y (mod p)`, walk `T3 m`):
  covers `q, 2q, …, m * q`; negative steps `-v` use `2q + (p - ((v + 2) * q) % p) ∈ (2q, 2q + p)`;
  the extra `+1` step uses `2q + (p - q % p)`; and the extra `+m` step uses `2q + rJumpM`
  (`f = false`) or `2q + rJumpM - p` (`f = true`), where `rJumpM = ((m - 2) * q) % p`, changing
  the block sum by `p` so one choice is coprime to `q`.

## Main result

* `exists_cyclic_ham_decomp_prime_mul` — `T_{pq}` has a cyclic Hamilton cycle decomposition for
  every pair of primes `7 ≤ p < q`.
-/

namespace AutoMath.OpenDiscovery

open Finset

namespace PrimePQ

open ThreeQ (T3 T3_iterate_ret T3_orbit T3_iterate_le)

/-! ### Large block `GL` (size `q = 2k + 1`, coordinates `x ↦ p * x`) -/

/-- The representative of `-p * v (mod q)` in `[1, q - 1]`. -/
def negArcL (m k v : ℕ) : ℕ :=
  (2 * k + 1) - ((2 * m + 1) * v) % (2 * k + 1)

/-- Arc length of the large block at coordinate `x ∈ [0, 2k]`. -/
def GL (m k : ℕ) (e : Bool) (x : ℕ) : ℕ :=
  if x ≤ k then
    if 2 * x < k then (2 * m + 1) * (k - 2 * x)
    else if x = (k + 1) / 2 then cond e (3 * k - m + 1) (k - m)
    else negArcL m k (2 * x - (k + 1))
  else if 2 * x ≤ 3 * k then (2 * m + 1) * (3 * k + 1 - 2 * x)
  else if x < 2 * k then negArcL m k (2 * x - 3 * k)
  else (2 * k + 1) + (2 * m + 1)

/-! ### Small block `GS` (size `p = 2m + 1`, coordinates `y ↦ q * y`) -/

/-- The representative of `-v * q (mod p)` in `(2q, 2q + p)`. -/
def negArcS (m k v : ℕ) : ℕ :=
  2 * (2 * k + 1) + ((2 * m + 1) - ((v + 2) * (2 * k + 1)) % (2 * m + 1))

/-- Remainder `((m - 2) * q) % p` used for the extra `+m` step of the small block. -/
def rJumpM (m k : ℕ) : ℕ :=
  ((m - 2) * (2 * k + 1)) % (2 * m + 1)

/-- Arc length of the small block at coordinate `y ∈ [0, 2m]`. -/
def GS (m k : ℕ) (f : Bool) (y : ℕ) : ℕ :=
  if y ≤ m then
    if 2 * y < m then (2 * k + 1) * (m - 2 * y)
    else if y = (m + 1) / 2 then
      cond f (2 * (2 * k + 1) + rJumpM m k - (2 * m + 1)) (2 * (2 * k + 1) + rJumpM m k)
    else negArcS m k (2 * y - (m + 1))
  else if 2 * y ≤ 3 * m then (2 * k + 1) * (3 * m + 1 - 2 * y)
  else if y < 2 * m then negArcS m k (2 * y - 3 * m)
  else 2 * (2 * k + 1) + ((2 * m + 1) - (2 * k + 1) % (2 * m + 1))

/-! ### Basic divisibility helpers -/

section Arithmetic

variable {m k : ℕ}

private lemma coprime_pq (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k) :
    Nat.Coprime (2 * m + 1) (2 * k + 1) :=
  (Nat.coprime_primes hp hq).2 (by omega)

private lemma p_mul_inv_q (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k) :
    ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * ((2 * m + 1 : ℕ) : ZMod (2 * k + 1))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one (2 * m + 1) (coprime_pq hp hq hmk)

private lemma q_mul_inv_p (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k) :
    ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * ((2 * k + 1 : ℕ) : ZMod (2 * m + 1))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one (2 * k + 1) (coprime_pq hp hq hmk).symm

private lemma mul_p_inj_zmod_q (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    {a b : ZMod (2 * k + 1)}
    (h : ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * a = ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * b) :
    a = b := by
  have hinv : ((2 * m + 1 : ℕ) : ZMod (2 * k + 1))⁻¹ * ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) = 1 :=
    (mul_comm _ _).trans (p_mul_inv_q hp hq hmk)
  rw [← one_mul a, ← hinv, mul_assoc, h, ← mul_assoc, hinv, one_mul]

private lemma mul_q_inj_zmod_p (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    {a b : ZMod (2 * m + 1)}
    (h : ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * a = ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * b) :
    a = b := by
  have hinv : ((2 * k + 1 : ℕ) : ZMod (2 * m + 1))⁻¹ * ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) = 1 :=
    (mul_comm _ _).trans (q_mul_inv_p hp hq hmk)
  rw [← one_mul a, ← hinv, mul_assoc, h, ← mul_assoc, hinv, one_mul]

private lemma not_dvd_of_pos_lt {a n : ℕ} (ha1 : 1 ≤ a) (ha2 : a < n) : ¬ n ∣ a :=
  Nat.not_dvd_of_pos_of_lt (by omega) ha2

private lemma mod_pos_of_not_dvd {a n : ℕ} (h : ¬ n ∣ a) : 0 < a % n :=
  Nat.pos_of_ne_zero (fun hz => h (Nat.dvd_of_mod_eq_zero hz))

private lemma negArcL_bounds (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2 * k + 1) :
    1 ≤ negArcL m k v ∧ negArcL m k v < 2 * k + 1 := by
  have hndvd : ¬ (2 * k + 1) ∣ (2 * m + 1) * v := by
    intro h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h1) (by omega)
    · exact not_dvd_of_pos_lt hv1 hv2 h2
  have hpos : 0 < ((2 * m + 1) * v) % (2 * k + 1) := mod_pos_of_not_dvd hndvd
  have hlt : ((2 * m + 1) * v) % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt _ (by omega)
  unfold negArcL
  omega

private lemma negArcL_zmod (v : ℕ) :
    ((negArcL m k v : ℕ) : ZMod (2 * k + 1)) =
      -(((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * (v : ZMod (2 * k + 1))) := by
  have hlt : ((2 * m + 1) * v) % (2 * k + 1) ≤ 2 * k + 1 :=
    le_of_lt (Nat.mod_lt _ (by omega))
  have heq : negArcL m k v + ((2 * m + 1) * v) % (2 * k + 1) = 2 * k + 1 := by
    unfold negArcL
    omega
  have hcast := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) heq
  rw [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, Nat.cast_mul] at hcast
  exact eq_neg_of_add_eq_zero_left hcast

private lemma negArcL_not_dvd_p (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    {v : ℕ} (hv2 : v ≤ k - 1) :
    ¬ (2 * m + 1) ∣ negArcL m k v := by
  have hmod_le : ((2 * m + 1) * v) % (2 * k + 1) ≤ 2 * k + 1 :=
    le_of_lt (Nat.mod_lt _ (by omega))
  set c := ((2 * m + 1) * v) / (2 * k + 1)
  have hdiv : (2 * k + 1) * c + ((2 * m + 1) * v) % (2 * k + 1) = (2 * m + 1) * v :=
    Nat.div_add_mod ((2 * m + 1) * v) (2 * k + 1)
  have hrel : negArcL m k v + (2 * m + 1) * v = (2 * k + 1) * (c + 1) := by
    unfold negArcL
    have : (2 * k + 1) * (c + 1) = (2 * k + 1) * c + (2 * k + 1) := by ring
    omega
  have hm1 : 1 ≤ m := by have := hp.two_le; omega
  have hv_lt : v + 1 ≤ k := by omega
  have hc_lt : c + 1 < 2 * m + 1 := by
    have hmul : (2 * m + 1) * v < (m + 1) * (2 * k + 1) := by nlinarith
    have hc_le : c < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 hmul
    omega
  intro hd
  have hd2 : (2 * m + 1) ∣ (2 * k + 1) * (c + 1) := by
    rw [← hrel]
    exact dvd_add hd (dvd_mul_right _ _)
  rcases hp.dvd_mul.mp hd2 with hq_dvd | hc_dvd
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hq_dvd) (by omega)
  · exact not_dvd_of_pos_lt (Nat.succ_pos c) hc_lt hc_dvd

private lemma GL_congr (hp : (2 * m + 1).Prime) (hmk : m < k)
    (e : Bool) {x : ℕ} (hx : x ≤ 2 * k) :
    ((GL m k e x : ℕ) : ZMod (2 * k + 1)) + ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * x =
      ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * (T3 k x : ZMod (2 * k + 1)) := by
  have hq0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
  unfold GL T3
  split_ifs with h1 h2 h3 h4 h5
  · have : (2 * m + 1) * (k - 2 * x) + (2 * m + 1) * x = (2 * m + 1) * (k - x) := by
      zify [show 2 * x ≤ k by omega, show x ≤ k by omega]; ring
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) this
  · cases e
    · simp only [Bool.cond_false]
      have : (k - m) + (2 * m + 1) * x + m * (2 * k + 1) = (2 * m + 1) * (x + k) := by
        zify [show m ≤ k by omega]; ring
      have hc := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) this
      push_cast at hq0 hc ⊢
      linear_combination hc - (m : ZMod (2 * k + 1)) * hq0
    · simp only [Bool.cond_true]
      have hm1 : 1 ≤ m := by have := hp.two_le; omega
      have : (3 * k - m + 1) + (2 * m + 1) * x + (m - 1) * (2 * k + 1) =
          (2 * m + 1) * (x + k) := by
        zify [show m ≤ 3 * k by omega, hm1]; ring
      have hc := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) this
      push_cast at hq0 hc ⊢
      linear_combination hc - ((m - 1 : ℕ) : ZMod (2 * k + 1)) * hq0
  · rw [negArcL_zmod]
    have hx' : (k + 1 - x : ℕ) + (2 * x - (k + 1) : ℕ) = x := by omega
    have hcx := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) hx'
    rw [Nat.cast_add] at hcx
    linear_combination -((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * hcx
  · have : (2 * m + 1) * (3 * k + 1 - 2 * x) + (2 * m + 1) * x =
        (2 * m + 1) * (3 * k + 1 - x) := by
      zify [show 2 * x ≤ 3 * k + 1 by omega, show x ≤ 3 * k + 1 by omega]; ring
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) this
  · rw [negArcL_zmod]
    have hx' : (3 * k - x : ℕ) + (2 * x - 3 * k : ℕ) = x := by omega
    have hcx := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) hx'
    rw [Nat.cast_add] at hcx
    linear_combination -((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * hcx
  · have hx2k : x = 2 * k := by omega
    subst hx2k
    have : ((2 * k + 1) + (2 * m + 1)) + (2 * m + 1) * (2 * k) =
        (2 * m + 2) * (2 * k + 1) := by ring
    have hc := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) this
    push_cast at hq0 hc ⊢
    linear_combination hc + (2 * (m : ZMod (2 * k + 1)) + 2) * hq0

private lemma GL_mem (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hm3 : 3 ≤ m) (hmk : m < k)
    (e : Bool) {x : ℕ} (hx : x ≤ 2 * k) :
    1 ≤ GL m k e x ∧ GL m k e x ≤ ((2 * m + 1) * (2 * k + 1) - 1) / 2 := by
  have hlim : ((2 * m + 1) * (2 * k + 1) - 1) / 2 = (2 * m + 1) * k + m := by
    have : (2 * m + 1) * (2 * k + 1) = 2 * ((2 * m + 1) * k + m) + 1 := by ring
    omega
  rw [hlim]
  unfold GL
  split_ifs with h1 h2 h3 h4 h5
  · have : 1 ≤ k - 2 * x ∧ k - 2 * x ≤ k := by omega
    constructor <;> nlinarith
  · cases e
    · simp only [Bool.cond_false]
      have : 1 ≤ k - m ∧ k - m ≤ k := by omega
      constructor <;> nlinarith
    · simp only [Bool.cond_true]
      have : 1 ≤ 3 * k - m + 1 ∧ 3 * k - m + 1 ≤ 3 * k := by omega
      constructor <;> nlinarith
  · have hb := negArcL_bounds hp hq hmk (v := 2 * x - (k + 1)) (by omega) (by omega)
    constructor <;> nlinarith
  · have : 1 ≤ 3 * k + 1 - 2 * x ∧ 3 * k + 1 - 2 * x ≤ k := by omega
    constructor <;> nlinarith
  · have hb := negArcL_bounds hp hq hmk (v := 2 * x - 3 * k) (by omega) (by omega)
    constructor <;> nlinarith
  · constructor <;> nlinarith

/-- Non-multiples of `p` in `GL` are never divisible by `p`, never divisible by `q`,
and strictly less than `2 * q`. -/
private lemma GL_not_dvd_p_of_nonpos (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (e : Bool) {x : ℕ}
    (hn1 : ¬ (x ≤ k ∧ 2 * x < k)) (hn2 : ¬ (k < x ∧ 2 * x ≤ 3 * k)) :
    ¬ (2 * m + 1) ∣ GL m k e x ∧ ¬ (2 * k + 1) ∣ GL m k e x ∧ GL m k e x < 2 * (2 * k + 1) := by
  unfold GL
  split_ifs with h1 h2 h3 h4 h5
  · exact absurd ⟨h1, h2⟩ hn1
  · cases e
    · simp only [Bool.cond_false]
      refine ⟨?_, not_dvd_of_pos_lt (by omega) (by omega), by omega⟩
      intro hd
      have : (2 * m + 1) ∣ 2 * (k - m) + (2 * m + 1) :=
        dvd_add (dvd_mul_of_dvd_right hd 2) dvd_rfl
      rw [show 2 * (k - m) + (2 * m + 1) = 2 * k + 1 by omega] at this
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp this) (by omega)
    · simp only [Bool.cond_true]
      refine ⟨?_, ?_, by omega⟩
      · intro hd
        have : (2 * m + 1) ∣ 2 * (3 * k - m + 1) + (2 * m + 1) :=
          dvd_add (dvd_mul_of_dvd_right hd 2) dvd_rfl
        rw [show 2 * (3 * k - m + 1) + (2 * m + 1) = 3 * (2 * k + 1) by omega] at this
        rcases hp.dvd_mul.mp this with h3d | hqd
        · exact absurd (Nat.le_of_dvd (by norm_num) h3d) (by omega)
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hqd) (by omega)
      · intro hd
        have hd' : (2 * k + 1) ∣ 3 * k - m + 1 - (2 * k + 1) :=
          (Nat.dvd_sub_iff_left (by omega) dvd_rfl).2 hd
        exact not_dvd_of_pos_lt (by omega) (by omega) hd'
  · have hb := negArcL_bounds hp hq hmk (v := 2 * x - (k + 1)) (by omega) (by omega)
    exact ⟨negArcL_not_dvd_p hp hq hmk (by omega),
      not_dvd_of_pos_lt hb.1 hb.2, by omega⟩
  · exact absurd ⟨by omega, h4⟩ hn2
  · have hb := negArcL_bounds hp hq hmk (v := 2 * x - 3 * k) (by omega) (by omega)
    exact ⟨negArcL_not_dvd_p hp hq hmk (by omega),
      not_dvd_of_pos_lt hb.1 hb.2, by omega⟩
  · refine ⟨?_, ?_, by omega⟩
    · intro hd
      have hqd : (2 * m + 1) ∣ 2 * k + 1 := (Nat.dvd_add_left dvd_rfl).1 hd
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hqd) (by omega)
    · intro hd
      have hpd : (2 * k + 1) ∣ 2 * m + 1 := (Nat.dvd_add_right dvd_rfl).1 hd
      exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hpd) (by omega)

private lemma GL_inj (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hm3 : 3 ≤ m) (hmk : m < k)
    (e : Bool) {x y : ℕ} (hx : x ≤ 2 * k) (hy : y ≤ 2 * k) (h : GL m k e x = GL m k e y) :
    x = y := by
  by_cases hpx : (x ≤ k ∧ 2 * x < k) ∨ (k < x ∧ 2 * x ≤ 3 * k)
  · have hdpx : (2 * m + 1) ∣ GL m k e x := by
      rcases hpx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · unfold GL; rw [ite_eq_left h1, ite_eq_left h2]; exact dvd_mul_right _ _
      · unfold GL; rw [ite_eq_right (by omega), ite_eq_left h2]; exact dvd_mul_right _ _
    have hpy : (y ≤ k ∧ 2 * y < k) ∨ (k < y ∧ 2 * y ≤ 3 * k) := by
      by_contra hny
      push Not at hny
      have hnd := (GL_not_dvd_p_of_nonpos hp hq hm3 hmk e
        (fun ⟨a, b⟩ => (not_lt.mpr (hny.1 a)) b) (fun ⟨a, b⟩ => (not_le.mpr (hny.2 a)) b)).1
      exact hnd (h ▸ hdpx)
    rcases hpx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hpy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · unfold GL at h
      rw [ite_eq_left hx1, ite_eq_left hx2, ite_eq_left hy1, ite_eq_left hy2] at h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m + 1) h; omega
    · unfold GL at h
      rw [ite_eq_left hx1, ite_eq_left hx2, ite_eq_right (by omega), ite_eq_left hy2] at h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m + 1) h; omega
    · unfold GL at h
      rw [ite_eq_right (by omega), ite_eq_left hx2, ite_eq_left hy1, ite_eq_left hy2] at h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m + 1) h; omega
    · unfold GL at h
      rw [ite_eq_right (by omega), ite_eq_left hx2, ite_eq_right (by omega), ite_eq_left hy2] at h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m + 1) h; omega
  · push Not at hpx
    have hny : ¬ ((y ≤ k ∧ 2 * y < k) ∨ (k < y ∧ 2 * y ≤ 3 * k)) := by
      intro hpy
      have hdpy : (2 * m + 1) ∣ GL m k e y := by
        rcases hpy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · unfold GL; rw [ite_eq_left h1, ite_eq_left h2]; exact dvd_mul_right _ _
        · unfold GL; rw [ite_eq_right (by omega), ite_eq_left h2]; exact dvd_mul_right _ _
      have hnd := (GL_not_dvd_p_of_nonpos hp hq hm3 hmk e
        (fun ⟨a, b⟩ => (not_lt.mpr (hpx.1 a)) b) (fun ⟨a, b⟩ => (not_le.mpr (hpx.2 a)) b)).1
      exact hnd (h.symm ▸ hdpy)
    push Not at hny
    have hneg_eq : ∀ {v1 v2 : ℕ}, 1 ≤ v1 → v1 ≤ k - 1 → 1 ≤ v2 → v2 ≤ k - 1 →
        negArcL m k v1 = negArcL m k v2 → v1 = v2 := by
      intro v1 v2 hv1a hv1b hv2a hv2b heq
      have hz := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) heq
      rw [negArcL_zmod, negArcL_zmod] at hz
      have hzv : (v1 : ZMod (2 * k + 1)) = (v2 : ZMod (2 * k + 1)) :=
        mul_p_inj_zmod_q hp hq hmk (neg_inj.mp hz)
      have hv := congrArg ZMod.val hzv
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hmid_ne_neg : ∀ {v : ℕ}, 1 ≤ v → v ≤ k - 1 →
        cond e (3 * k - m + 1) (k - m) ≠ negArcL m k v := by
      intro v hv1 hv2 heq
      have hb := negArcL_bounds hp hq hmk hv1 (by omega)
      cases e
      · simp only [Bool.cond_false] at heq
        have hz := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) heq
        rw [negArcL_zmod] at hz
        have hkm : ((k - m : ℕ) : ZMod (2 * k + 1)) =
            ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * (k : ZMod (2 * k + 1)) := by
          have hq0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
          have : (k - m) + m * (2 * k + 1) = (2 * m + 1) * k := by zify [show m ≤ k by omega]; ring
          have hc := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) this
          push_cast at hq0 hc ⊢
          linear_combination hc - (m : ZMod (2 * k + 1)) * hq0
        rw [hkm] at hz
        have hkv : ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * ((k + v : ℕ) : ZMod (2 * k + 1)) =
            ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * 0 := by
          push_cast at hz ⊢; linear_combination hz
        have h0 := mul_p_inj_zmod_q hp hq hmk hkv
        have hdvd := (ZMod.natCast_eq_zero_iff (k + v) (2 * k + 1)).1 h0
        exact not_dvd_of_pos_lt (by omega) (by omega) hdvd
      · simp only [Bool.cond_true] at heq
        omega
    have hmid_ne_last : cond e (3 * k - m + 1) (k - m) ≠ (2 * k + 1) + (2 * m + 1) := by
      cases e
      · simp only [Bool.cond_false]; omega
      · simp only [Bool.cond_true]
        intro heq
        have hd : (2 * m + 1) ∣ 2 * k + 1 := ⟨3, by omega⟩
        exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (by omega)
    have hneg_ne_last : ∀ {v : ℕ}, 1 ≤ v → v ≤ k - 1 →
        negArcL m k v ≠ (2 * k + 1) + (2 * m + 1) := by
      intro v hv1 hv2 heq
      have hb := negArcL_bounds hp hq hmk hv1 (by omega)
      omega
    unfold GL at h
    split_ifs at h with hx1 hx2 hx3 hx4 hx5 hy1 hy2 hy3 hy4 hy5
    all_goals first
      | omega
      | exact absurd h (hmid_ne_neg (by omega) (by omega))
      | exact absurd h.symm (hmid_ne_neg (by omega) (by omega))
      | exact absurd h (hneg_ne_last (by omega) (by omega))
      | exact absurd h.symm (hneg_ne_last (by omega) (by omega))
      | (have := hneg_eq (by omega) (by omega) (by omega) (by omega) h; omega)

private lemma GL_hit (e : Bool) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∃ x ≤ 2 * k, GL m k e x = (2 * m + 1) * j := by
  refine ⟨if (k - j) % 2 = 0 then (k - j) / 2 else (3 * k + 1 - j) / 2, ?_, ?_⟩
  · split_ifs <;> omega
  · unfold GL
    split_ifs <;> first | omega | (congr 1; omega)

private lemma GL_flip (hm3 : 3 ≤ m) (hmk : m < k) (x : ℕ) :
    GL m k true x = GL m k false x + if x = (k + 1) / 2 then 2 * k + 1 else 0 := by
  unfold GL
  split_ifs <;> first | omega | (simp only [Bool.cond_true, Bool.cond_false]; omega)

private lemma sum_GL_flip (hm3 : 3 ≤ m) (hmk : m < k) :
    ∑ x ∈ range (2 * k + 1), GL m k true x =
      ∑ x ∈ range (2 * k + 1), GL m k false x + (2 * k + 1) := by
  rw [sum_congr rfl (fun x _ => GL_flip hm3 hmk x), sum_add_distrib, sum_ite_eq']
  have hmem : (k + 1) / 2 ∈ range (2 * k + 1) := mem_range.2 (by omega)
  simp [hmem]

/-! ### Small block `GS` arithmetic -/

private lemma rJumpM_bounds (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) :
    1 ≤ rJumpM m k ∧ rJumpM m k < 2 * m + 1 := by
  have hndvd : ¬ (2 * m + 1) ∣ (m - 2) * (2 * k + 1) := by
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact not_dvd_of_pos_lt (by omega) (by omega) h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp h2) (by omega)
  exact ⟨mod_pos_of_not_dvd hndvd, Nat.mod_lt _ (by omega)⟩

private lemma negArcS_bounds (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ m - 1) :
    2 * (2 * k + 1) + 1 ≤ negArcS m k v ∧ negArcS m k v < 2 * (2 * k + 1) + (2 * m + 1) := by
  have hndvd : ¬ (2 * m + 1) ∣ (v + 2) * (2 * k + 1) := by
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact not_dvd_of_pos_lt (by omega) (by omega) h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp h2) (by omega)
  have hpos : 0 < ((v + 2) * (2 * k + 1)) % (2 * m + 1) := mod_pos_of_not_dvd hndvd
  have hlt : ((v + 2) * (2 * k + 1)) % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt _ (by omega)
  unfold negArcS
  omega

private lemma negArcS_zmod (v : ℕ) :
    ((negArcS m k v : ℕ) : ZMod (2 * m + 1)) =
      -(((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (v : ZMod (2 * m + 1))) := by
  have hp0 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  have hlt : ((v + 2) * (2 * k + 1)) % (2 * m + 1) ≤ 2 * m + 1 :=
    le_of_lt (Nat.mod_lt _ (by omega))
  have heq : negArcS m k v + ((v + 2) * (2 * k + 1)) % (2 * m + 1) =
      2 * (2 * k + 1) + (2 * m + 1) := by
    unfold negArcS
    omega
  have hcast := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) heq
  rw [Nat.cast_add, ZMod.natCast_mod] at hcast
  push_cast at hp0 hcast ⊢
  linear_combination hcast + hp0

private lemma GS_congr (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (f : Bool) {y : ℕ} (hy : y ≤ 2 * m) :
    ((GS m k f y : ℕ) : ZMod (2 * m + 1)) + ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * y =
      ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (T3 m y : ZMod (2 * m + 1)) := by
  have hp0 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  unfold GS T3
  split_ifs with h1 h2 h3 h4 h5
  · have : (2 * k + 1) * (m - 2 * y) + (2 * k + 1) * y = (2 * k + 1) * (m - y) := by
      zify [show 2 * y ≤ m by omega, show y ≤ m by omega]; ring
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) this
  · have hr := rJumpM_bounds hp hq hm3 hmk
    have hr_zmod : ((rJumpM m k : ℕ) : ZMod (2 * m + 1)) =
        ((m - 2 : ℕ) : ZMod (2 * m + 1)) * ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) := by
      unfold rJumpM; rw [ZMod.natCast_mod, Nat.cast_mul]
    have hmid_val : ((cond f (2 * (2 * k + 1) + rJumpM m k - (2 * m + 1))
        (2 * (2 * k + 1) + rJumpM m k) : ℕ) : ZMod (2 * m + 1)) =
        ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (m : ZMod (2 * m + 1)) := by
      have hm2 : ((m - 2 : ℕ) : ZMod (2 * m + 1)) + 2 = (m : ZMod (2 * m + 1)) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) (show m - 2 + 2 = m by omega)
      cases f
      · simp only [Bool.cond_false]
        rw [Nat.cast_add, Nat.cast_mul, hr_zmod]
        linear_combination ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * hm2
      · simp only [Bool.cond_true]
        have hsub : (2 * (2 * k + 1) + rJumpM m k - (2 * m + 1)) + (2 * m + 1) =
            2 * (2 * k + 1) + rJumpM m k := by omega
        have hc := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) hsub
        rw [Nat.cast_add, hp0, add_zero, Nat.cast_add, Nat.cast_mul, hr_zmod] at hc
        rw [hc]
        linear_combination ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * hm2
    rw [hmid_val]; push_cast; ring
  · rw [negArcS_zmod]
    have hy' : (m + 1 - y : ℕ) + (2 * y - (m + 1) : ℕ) = y := by omega
    have hcy := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) hy'
    rw [Nat.cast_add] at hcy
    linear_combination -((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * hcy
  · have : (2 * k + 1) * (3 * m + 1 - 2 * y) + (2 * k + 1) * y =
        (2 * k + 1) * (3 * m + 1 - y) := by
      zify [show 2 * y ≤ 3 * m + 1 by omega, show y ≤ 3 * m + 1 by omega]; ring
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) this
  · rw [negArcS_zmod]
    have hy' : (3 * m - y : ℕ) + (2 * y - 3 * m : ℕ) = y := by omega
    have hcy := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) hy'
    rw [Nat.cast_add] at hcy
    linear_combination -((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * hcy
  · have hy2m : y = 2 * m := by omega
    subst hy2m
    have hmod_le : (2 * k + 1) % (2 * m + 1) ≤ 2 * m + 1 := le_of_lt (Nat.mod_lt _ (by omega))
    have heq : 2 * (2 * k + 1) + ((2 * m + 1) - (2 * k + 1) % (2 * m + 1)) +
        (2 * k + 1) % (2 * m + 1) = 2 * (2 * k + 1) + (2 * m + 1) := by omega
    have hc := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) heq
    rw [Nat.cast_add, ZMod.natCast_mod] at hc
    push_cast at hp0 hc ⊢
    linear_combination hc + (2 * (k : ZMod (2 * m + 1)) + 2) * hp0

private lemma GS_mem (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (f : Bool) {y : ℕ} :
    1 ≤ GS m k f y ∧ GS m k f y ≤ ((2 * m + 1) * (2 * k + 1) - 1) / 2 := by
  have hlim : ((2 * m + 1) * (2 * k + 1) - 1) / 2 = m * (2 * k + 1) + k := by
    have : (2 * m + 1) * (2 * k + 1) = 2 * (m * (2 * k + 1) + k) + 1 := by ring
    omega
  rw [hlim]
  unfold GS
  split_ifs with h1 h2 h3 h4 h5
  · have : 1 ≤ m - 2 * y ∧ m - 2 * y ≤ m := by omega
    constructor <;> nlinarith
  · have hr := rJumpM_bounds hp hq hm3 hmk
    cases f
    · simp only [Bool.cond_false]
      have : 2 * (2 * k + 1) + rJumpM m k ≤ 3 * (2 * k + 1) := by omega
      constructor <;> nlinarith
    · simp only [Bool.cond_true]
      have : 1 ≤ 2 * (2 * k + 1) + rJumpM m k - (2 * m + 1) ∧
          2 * (2 * k + 1) + rJumpM m k - (2 * m + 1) ≤ 2 * (2 * k + 1) := by omega
      constructor <;> nlinarith
  · have hb := negArcS_bounds hp hq hm3 hmk (v := 2 * y - (m + 1)) (by omega) (by omega)
    constructor <;> nlinarith
  · have : 1 ≤ 3 * m + 1 - 2 * y ∧ 3 * m + 1 - 2 * y ≤ m := by omega
    constructor <;> nlinarith
  · have hb := negArcS_bounds hp hq hm3 hmk (v := 2 * y - 3 * m) (by omega) (by omega)
    constructor <;> nlinarith
  · have hndvd : ¬ (2 * m + 1) ∣ 2 * k + 1 := fun hd =>
      absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (by omega)
    have hpos : 0 < (2 * k + 1) % (2 * m + 1) := mod_pos_of_not_dvd hndvd
    have hlt : (2 * k + 1) % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt _ (by omega)
    have : 2 * (2 * k + 1) + ((2 * m + 1) - (2 * k + 1) % (2 * m + 1)) ≤ 3 * (2 * k + 1) := by
      omega
    constructor <;> nlinarith

/-- Every value of `GS` is NOT divisible by `p`. -/
private lemma GS_not_dvd_p (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (f : Bool) {y : ℕ} (hy : y ≤ 2 * m) :
    ¬ (2 * m + 1) ∣ GS m k f y := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hcg := GS_congr hp hq hm3 hmk f hy
  intro h0
  rw [h0, zero_add] at hcg
  have hTy : (y : ZMod (2 * m + 1)) = (T3 m y : ZMod (2 * m + 1)) :=
    mul_q_inj_zmod_p hp hq hmk hcg
  have hv := congrArg ZMod.val hTy
  have hTle : T3 m y ≤ 2 * m := ThreeQ.T3_le (by omega) hy
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  unfold T3 at hv
  split_ifs at hv <;> omega

private lemma GS_nonpos_not_dvd_q (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (f : Bool) {y : ℕ}
    (hn1 : ¬ (y ≤ m ∧ 2 * y < m)) (hn2 : ¬ (m < y ∧ 2 * y ≤ 3 * m)) :
    ¬ (2 * k + 1) ∣ GS m k f y := by
  have hq_not_mid : ∀ a, 2 * k + 1 < a → a < 2 * (2 * k + 1) → ¬ (2 * k + 1) ∣ a := by
    intro a h1 h2 hd
    have hsub : (2 * k + 1) ∣ a - (2 * k + 1) := (Nat.dvd_sub_iff_left (by omega) dvd_rfl).2 hd
    exact not_dvd_of_pos_lt (by omega) (by omega) hsub
  have hq_not_hi : ∀ a, 2 * (2 * k + 1) < a → a < 3 * (2 * k + 1) → ¬ (2 * k + 1) ∣ a := by
    intro a h1 h2 hd
    have hsub : (2 * k + 1) ∣ a - 2 * (2 * k + 1) :=
      (Nat.dvd_sub_iff_left (by omega) (dvd_mul_left _ 2)).2 hd
    exact not_dvd_of_pos_lt (by omega) (by omega) hsub
  unfold GS
  split_ifs with h1 h2 h3 h4 h5
  · exact absurd ⟨h1, h2⟩ hn1
  · have hr := rJumpM_bounds hp hq hm3 hmk
    cases f
    · simp only [Bool.cond_false]; exact hq_not_hi _ (by omega) (by omega)
    · simp only [Bool.cond_true]; exact hq_not_mid _ (by omega) (by omega)
  · have hb := negArcS_bounds hp hq hm3 hmk (v := 2 * y - (m + 1)) (by omega) (by omega)
    exact hq_not_hi _ (by omega) (by omega)
  · exact absurd ⟨by omega, h4⟩ hn2
  · have hb := negArcS_bounds hp hq hm3 hmk (v := 2 * y - 3 * m) (by omega) (by omega)
    exact hq_not_hi _ (by omega) (by omega)
  · have hndvd : ¬ (2 * m + 1) ∣ 2 * k + 1 := fun hd =>
      absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (by omega)
    have hpos : 0 < (2 * k + 1) % (2 * m + 1) := mod_pos_of_not_dvd hndvd
    have hlt : (2 * k + 1) % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt _ (by omega)
    exact hq_not_hi _ (by omega) (by omega)

private lemma GS_inj (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (f : Bool) {y z : ℕ} (hy : y ≤ 2 * m) (hz : z ≤ 2 * m)
    (h : GS m k f y = GS m k f z) : y = z := by
  by_cases hpy : (y ≤ m ∧ 2 * y < m) ∨ (m < y ∧ 2 * y ≤ 3 * m)
  · have hdy : (2 * k + 1) ∣ GS m k f y := by
      rcases hpy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · unfold GS; rw [ite_eq_left h1, ite_eq_left h2]; exact dvd_mul_right _ _
      · unfold GS; rw [ite_eq_right (by omega), ite_eq_left h2]; exact dvd_mul_right _ _
    have hpz : (z ≤ m ∧ 2 * z < m) ∨ (m < z ∧ 2 * z ≤ 3 * m) := by
      by_contra hnz; push Not at hnz
      exact GS_nonpos_not_dvd_q hp hq hm3 hmk f
        (fun ⟨a, b⟩ => (not_lt.mpr (hnz.1 a)) b) (fun ⟨a, b⟩ => (not_le.mpr (hnz.2 a)) b) (h ▸ hdy)
    rcases hpy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> rcases hpz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
    · unfold GS at h
      rw [ite_eq_left hy1, ite_eq_left hy2, ite_eq_left hz1, ite_eq_left hz2] at h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k + 1) h; omega
    · unfold GS at h
      rw [ite_eq_left hy1, ite_eq_left hy2, ite_eq_right (by omega), ite_eq_left hz2] at h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k + 1) h; omega
    · unfold GS at h
      rw [ite_eq_right (by omega), ite_eq_left hy2, ite_eq_left hz1, ite_eq_left hz2] at h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k + 1) h; omega
    · unfold GS at h
      rw [ite_eq_right (by omega), ite_eq_left hy2, ite_eq_right (by omega), ite_eq_left hz2] at h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k + 1) h; omega
  · push Not at hpy
    have hnz : ¬ ((z ≤ m ∧ 2 * z < m) ∨ (m < z ∧ 2 * z ≤ 3 * m)) := by
      intro hpz
      have hdz : (2 * k + 1) ∣ GS m k f z := by
        rcases hpz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · unfold GS; rw [ite_eq_left h1, ite_eq_left h2]; exact dvd_mul_right _ _
        · unfold GS; rw [ite_eq_right (by omega), ite_eq_left h2]; exact dvd_mul_right _ _
      exact GS_nonpos_not_dvd_q hp hq hm3 hmk f
        (fun ⟨a, b⟩ => (not_lt.mpr (hpy.1 a)) b) (fun ⟨a, b⟩ => (not_le.mpr (hpy.2 a)) b)
        (h.symm ▸ hdz)
    push Not at hnz
    have hcy := GS_congr hp hq hm3 hmk f hy
    have hcz := GS_congr hp hq hm3 hmk f hz
    have hcast : ((GS m k f y : ℕ) : ZMod (2 * m + 1)) = ((GS m k f z : ℕ) : ZMod (2 * m + 1)) :=
      congrArg Nat.cast h
    have hdiff : ((T3 m y : ZMod (2 * m + 1)) - y) = ((T3 m z : ZMod (2 * m + 1)) - z) := by
      apply mul_q_inj_zmod_p hp hq hmk
      linear_combination hcast + hcz - hcy
    have step_zmod : ∀ {u : ℕ}, u ≤ 2 * m → (u ≤ m → m ≤ 2 * u) → (m < u → 3 * m < 2 * u) →
        ((T3 m u : ZMod (2 * m + 1)) - u) =
          if u = (m + 1) / 2 then (m : ZMod (2 * m + 1))
          else if u = 2 * m then ((1 : ℕ) : ZMod (2 * m + 1))
          else if u ≤ m then ((2 * m + 1 - (2 * u - (m + 1)) : ℕ) : ZMod (2 * m + 1))
          else ((2 * m + 1 - (2 * u - 3 * m) : ℕ) : ZMod (2 * m + 1)) := by
      intro u hu hu1 hu2
      have hp0 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
      unfold T3
      split_ifs <;> try (exfalso; omega)
      · push_cast; ring
      · have : (m + 1 - u) + (2 * u - (m + 1)) = u := by omega
        have h1 : (2 * m + 1 - (2 * u - (m + 1))) + (2 * u - (m + 1)) = 2 * m + 1 := by omega
        have c1 := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) this
        have c2 := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) h1
        rw [Nat.cast_add] at c1 c2; rw [hp0] at c2; linear_combination c1 - c2
      · have : (3 * m - u) + (2 * u - 3 * m) = u := by omega
        have h1 : (2 * m + 1 - (2 * u - 3 * m)) + (2 * u - 3 * m) = 2 * m + 1 := by omega
        have c1 := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) this
        have c2 := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) h1
        rw [Nat.cast_add] at c1 c2; rw [hp0] at c2; linear_combination c1 - c2
      · have : 1 + u = 2 * m + 1 := by omega
        have hc := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) this
        rw [Nat.cast_add, hp0] at hc
        rw [Nat.cast_zero]; linear_combination -hc
    rw [step_zmod hy hpy.1 hpy.2, step_zmod hz hnz.1 hnz.2] at hdiff
    have hval := congrArg ZMod.val hdiff
    split_ifs at hval
    all_goals
      repeat rw [ZMod.val_natCast_of_lt (by omega)] at hval
      omega

private lemma GS_hit (f : Bool) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∃ y ≤ 2 * m, GS m k f y = (2 * k + 1) * j := by
  refine ⟨if (m - j) % 2 = 0 then (m - j) / 2 else (3 * m + 1 - j) / 2, ?_, ?_⟩
  · split_ifs <;> omega
  · unfold GS
    split_ifs <;> first | omega | (congr 1; omega)

private lemma GS_flip (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (y : ℕ) :
    GS m k false y = GS m k true y + if y = (m + 1) / 2 then 2 * m + 1 else 0 := by
  have hr := rJumpM_bounds hp hq hm3 hmk
  unfold GS
  split_ifs <;> first | omega | (simp only [Bool.cond_true, Bool.cond_false]; omega)

private lemma sum_GS_flip (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) :
    ∑ y ∈ range (2 * m + 1), GS m k false y =
      ∑ y ∈ range (2 * m + 1), GS m k true y + (2 * m + 1) := by
  rw [sum_congr rfl (fun y _ => GS_flip hp hq hm3 hmk y), sum_add_distrib, sum_ite_eq']
  have hmem : (m + 1) / 2 ∈ range (2 * m + 1) := mem_range.2 (by omega)
  simp [hmem]

/-! ### Block disjointness (`GL ≠ GS`) -/

private lemma GL_ne_GS (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (e f : Bool) {x y : ℕ} (hy : y ≤ 2 * m) :
    GL m k e x ≠ GS m k f y := by
  intro heq
  have hndp := GS_not_dvd_p hp hq hm3 hmk f hy
  have hnx1 : ¬ (x ≤ k ∧ 2 * x < k) := by
    rintro ⟨a, b⟩
    apply hndp; rw [← heq]; unfold GL; rw [ite_eq_left a, ite_eq_left b]; exact dvd_mul_right _ _
  have hnx2 : ¬ (k < x ∧ 2 * x ≤ 3 * k) := by
    rintro ⟨a, b⟩
    apply hndp; rw [← heq]; unfold GL; rw [ite_eq_right (by omega), ite_eq_left b]
    exact dvd_mul_right _ _
  have ⟨_, hndq, hlt2q⟩ := GL_not_dvd_p_of_nonpos hp hq hm3 hmk e hnx1 hnx2
  have hr := rJumpM_bounds hp hq hm3 hmk
  have hGS_lt : GS m k f y < 2 * (2 * k + 1) := heq ▸ hlt2q
  have hGS_case : f = true ∧ y = (m + 1) / 2 ∧
      GS m k f y = 2 * (2 * k + 1) + rJumpM m k - (2 * m + 1) := by
    unfold GS at heq hGS_lt
    split_ifs at heq hGS_lt with a1 a2 a3 a4 a5
    · exfalso; apply hndq; rw [heq]; exact dvd_mul_right _ _
    · cases f
      · simp only [Bool.cond_false] at hGS_lt; omega
      · simp only [Bool.cond_true] at heq hGS_lt
        exact ⟨rfl, a3, by unfold GS; rw [ite_eq_left a1, ite_eq_right a2, ite_eq_left a3]; rfl⟩
    · have hb := negArcS_bounds hp hq hm3 hmk (v := 2 * y - (m + 1)) (by omega) (by omega); omega
    · exfalso; apply hndq; rw [heq]; exact dvd_mul_right _ _
    · have hb := negArcS_bounds hp hq hm3 hmk (v := 2 * y - 3 * m) (by omega) (by omega); omega
    · have hndvd : ¬ (2 * m + 1) ∣ 2 * k + 1 := fun hd =>
        absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (by omega)
      have hpos : 0 < (2 * k + 1) % (2 * m + 1) := mod_pos_of_not_dvd hndvd
      have hlt : (2 * k + 1) % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt _ (by omega)
      omega
  obtain ⟨rfl, rfl, hGSval⟩ := hGS_case
  have hGS_gt_q : 2 * k + 1 < GS m k true ((m + 1) / 2) := by omega
  have hGS_mod : ((GS m k true ((m + 1) / 2) : ℕ) : ZMod (2 * m + 1)) =
      ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (m : ZMod (2 * m + 1)) := by
    have hc := GS_congr hp hq hm3 hmk true (y := (m + 1) / 2) (by omega)
    have hT : T3 m ((m + 1) / 2) = (m + 1) / 2 + m := by
      unfold T3; rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    rw [hT] at hc; push_cast at hc ⊢; linear_combination hc
  have hGL_gt_q : 2 * k + 1 < GL m k e x := heq ▸ hGS_gt_q
  have hGL_mod : ((GL m k e x : ℕ) : ZMod (2 * m + 1)) =
      ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (m : ZMod (2 * m + 1)) :=
    (congrArg Nat.cast heq).trans hGS_mod
  unfold GL at hGL_gt_q hGL_mod
  split_ifs at hGL_gt_q hGL_mod with b1 b2 b3 b4 b5
  · exact absurd ⟨b1, b2⟩ hnx1
  · cases e
    · simp only [Bool.cond_false] at hGL_gt_q; omega
    · simp only [Bool.cond_true] at hGL_mod
      have h2 := congrArg (fun z : ZMod (2 * m + 1) => 2 * z) hGL_mod
      have h3q : (2 : ZMod (2 * m + 1)) * ((3 * k - m + 1 : ℕ) : ZMod (2 * m + 1)) =
          3 * ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) := by
        have : 2 * (3 * k - m + 1) + (2 * m + 1) = 3 * (2 * k + 1) := by omega
        have hc := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) this
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, add_zero] at hc
        simpa using hc
      have hneg : (2 : ZMod (2 * m + 1)) *
          (((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (m : ZMod (2 * m + 1))) =
          -((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) := by
        have hp0 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hp0
        linear_combination ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * hp0
      rw [h3q, hneg] at h2
      have h4q : ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * ((4 : ℕ) : ZMod (2 * m + 1)) =
          ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * 0 := by
        push_cast at h2 ⊢; linear_combination h2
      have h4z := mul_q_inj_zmod_p hp hq hmk h4q
      have hd4 : (2 * m + 1) ∣ 4 := (ZMod.natCast_eq_zero_iff 4 (2 * m + 1)).1 h4z
      exact absurd (Nat.le_of_dvd (by norm_num) hd4) (by omega)
  · have hb := negArcL_bounds hp hq hmk (v := 2 * x - (k + 1)) (by omega) (by omega); omega
  · exact absurd ⟨by omega, b4⟩ hnx2
  · have hb := negArcL_bounds hp hq hmk (v := 2 * x - 3 * k) (by omega) (by omega); omega
  · have hqp : (((2 * k + 1) + (2 * m + 1) : ℕ) : ZMod (2 * m + 1)) =
        ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * ((1 : ℕ) : ZMod (2 * m + 1)) := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one, mul_one]
    rw [hqp] at hGL_mod
    have hm1 := mul_q_inj_zmod_p hp hq hmk hGL_mod
    have hv := congrArg ZMod.val hm1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega

end Arithmetic

/-! ### Assembling `qBlockPQ` and `pBlockPQ` -/

section Blocks

variable (m k : ℕ)

/-- Coordinate `x ∈ [0, 2k]` of residue `r = p * x` modulo `q = 2k + 1`. -/
def xL (r : ZMod (2 * k + 1)) : ℕ := (r * ((2 * m + 1 : ℕ) : ZMod (2 * k + 1))⁻¹).val

/-- Arc lengths of the large block (size `q`). -/
def qStepPQ (e : Bool) (r : ZMod (2 * k + 1)) : ℕ := GL m k e (xL m k r)

/-- Projected dynamics of `qBlockPQ` on `ZMod (2k + 1)`. -/
def qtauPQ (e : Bool) (r : ZMod (2 * k + 1)) : ZMod (2 * k + 1) :=
  r + ((qStepPQ m k e r : ℕ) : ZMod (2 * k + 1))

/-- The large block of `T_{pq}` (size `q = 2k + 1`). -/
def qBlockPQ (e : Bool) : Block ((2 * m + 1) * (2 * k + 1)) where
  d := 2 * k + 1
  dvd := dvd_mul_left _ _
  step := qStepPQ m k e

/-- Coordinate `y ∈ [0, 2m]` of residue `r = q * y` modulo `p = 2m + 1`. -/
def yS (r : ZMod (2 * m + 1)) : ℕ := (r * ((2 * k + 1 : ℕ) : ZMod (2 * m + 1))⁻¹).val

/-- Arc lengths of the small block (size `p`). -/
def pStepPQ (f : Bool) (r : ZMod (2 * m + 1)) : ℕ := GS m k f (yS m k r)

/-- Projected dynamics of `pBlockPQ` on `ZMod (2m + 1)`. -/
def ptauPQ (f : Bool) (r : ZMod (2 * m + 1)) : ZMod (2 * m + 1) :=
  r + ((pStepPQ m k f r : ℕ) : ZMod (2 * m + 1))

/-- The small block of `T_{pq}` (size `p = 2m + 1`). -/
def pBlockPQ (f : Bool) : Block ((2 * m + 1) * (2 * k + 1)) where
  d := 2 * m + 1
  dvd := dvd_mul_right _ _
  step := pStepPQ m k f

variable {m k}

private lemma xL_lt (r : ZMod (2 * k + 1)) : xL m k r < 2 * k + 1 := ZMod.val_lt _

private lemma yS_lt (r : ZMod (2 * m + 1)) : yS m k r < 2 * m + 1 := ZMod.val_lt _

private lemma p_mul_xL (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    (r : ZMod (2 * k + 1)) :
    ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * ((xL m k r : ℕ) : ZMod (2 * k + 1)) = r := by
  rw [xL, ZMod.natCast_zmod_val, mul_comm r, ← mul_assoc, p_mul_inv_q hp hq hmk, one_mul]

private lemma xL_p_mul (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    {x : ℕ} (hx : x < 2 * k + 1) :
    xL m k (((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * (x : ZMod (2 * k + 1))) = x := by
  rw [xL, show ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * (x : ZMod (2 * k + 1)) *
      ((2 * m + 1 : ℕ) : ZMod (2 * k + 1))⁻¹ =
      (x : ZMod (2 * k + 1)) * (((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) *
        ((2 * m + 1 : ℕ) : ZMod (2 * k + 1))⁻¹) by ring,
    p_mul_inv_q hp hq hmk, mul_one, ZMod.val_natCast_of_lt hx]

private lemma sum_qStepPQ (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    (e : Bool) :
    ∑ r : ZMod (2 * k + 1), qStepPQ m k e r = ∑ x ∈ range (2 * k + 1), GL m k e x := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective (fun r => (⟨xL m k r, xL_lt r⟩ : Fin (2 * k + 1))) ?_ _ _
    fun _ => rfl
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨fun x => ⟨((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * ((x : ℕ) : ZMod (2 * k + 1)),
    Fin.ext (xL_p_mul hp hq hmk x.2)⟩, by simp [ZMod.card]⟩

private lemma qtauPQ_step (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    (e : Bool) {x : ℕ} (hx : x ≤ 2 * k) :
    qtauPQ m k e (((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * (x : ZMod (2 * k + 1))) =
      ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * ((T3 k x : ℕ) : ZMod (2 * k + 1)) := by
  rw [qtauPQ, qStepPQ, xL_p_mul hp hq hmk (by omega),
    add_comm (((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * (x : ZMod (2 * k + 1)))]
  exact GL_congr hp hmk e hx

private lemma qtauPQ_iter (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    (e : Bool) (t : ℕ) :
    (qtauPQ m k e)^[t] 0 =
      ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * (((T3 k)^[t] 0 : ℕ) : ZMod (2 * k + 1)) := by
  have hk1 : 1 ≤ k := by omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      qtauPQ_step hp hq hmk e (T3_iterate_le hk1 t)]

private lemma qBlockPQ_good (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (e : Bool)
    (hS : ¬ (2 * m + 1) ∣ ∑ x ∈ range (2 * k + 1), GL m k e x) : (qBlockPQ m k e).Good := by
  have hk1 : 1 ≤ k := by omega
  have horb : ∀ r : ZMod (2 * k + 1), ∃ t < 2 * k + 1, (qtauPQ m k e)^[t] 0 = r := by
    intro r
    obtain ⟨t, ht, hxt⟩ := T3_orbit hk1 (Nat.le_of_lt_succ (xL_lt r))
    exact ⟨t, ht, by rw [qtauPQ_iter hp hq hmk e, hxt, p_mul_xL hp hq hmk]⟩
  have hret : (qtauPQ m k e)^[2 * k + 1] 0 = 0 := by
    rw [qtauPQ_iter hp hq hmk e, T3_iterate_ret hk1]; simp
  have hdvd : 2 * k + 1 ∣ ∑ r : ZMod (2 * k + 1), qStepPQ m k e r :=
    Block.dvd_sum_of (B := qBlockPQ m k e) horb hret
  have hgcd : Nat.gcd (∑ r : ZMod (2 * k + 1), qStepPQ m k e r)
      ((2 * m + 1) * (2 * k + 1)) = 2 * k + 1 := by
    rw [sum_qStepPQ hp hq hmk] at hdvd ⊢
    have hSp : Nat.Coprime (∑ x ∈ range (2 * k + 1), GL m k e x) (2 * m + 1) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hS).symm
    rw [Nat.Coprime.gcd_mul _ (coprime_pq hp hq hmk), hSp.gcd_eq_one,
      Nat.gcd_eq_right hdvd, one_mul]
  have hinj : Function.Injective (qStepPQ m k e) := by
    intro r r' h
    have hx := GL_inj hp hq hm3 hmk e (Nat.le_of_lt_succ (xL_lt r))
      (Nat.le_of_lt_succ (xL_lt r')) h
    have e1 := p_mul_xL hp hq hmk r
    have e2 := p_mul_xL hp hq hmk r'
    rw [hx] at e1
    exact e1.symm.trans e2
  refine ⟨fun r => Finset.mem_Icc.2 (GL_mem hp hq hm3 hmk e (Nat.le_of_lt_succ (xL_lt r))),
    hinj, horb, hret, hgcd⟩

private lemma q_mul_yS (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    (r : ZMod (2 * m + 1)) :
    ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * ((yS m k r : ℕ) : ZMod (2 * m + 1)) = r := by
  rw [yS, ZMod.natCast_zmod_val, mul_comm r, ← mul_assoc, q_mul_inv_p hp hq hmk, one_mul]

private lemma yS_q_mul (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    {y : ℕ} (hy : y < 2 * m + 1) :
    yS m k (((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (y : ZMod (2 * m + 1))) = y := by
  rw [yS, show ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (y : ZMod (2 * m + 1)) *
      ((2 * k + 1 : ℕ) : ZMod (2 * m + 1))⁻¹ =
      (y : ZMod (2 * m + 1)) * (((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) *
        ((2 * k + 1 : ℕ) : ZMod (2 * m + 1))⁻¹) by ring,
    q_mul_inv_p hp hq hmk, mul_one, ZMod.val_natCast_of_lt hy]

private lemma sum_pStepPQ (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime) (hmk : m < k)
    (f : Bool) :
    ∑ r : ZMod (2 * m + 1), pStepPQ m k f r = ∑ y ∈ range (2 * m + 1), GS m k f y := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective (fun r => (⟨yS m k r, yS_lt r⟩ : Fin (2 * m + 1))) ?_ _ _
    fun _ => rfl
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨fun y => ⟨((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * ((y : ℕ) : ZMod (2 * m + 1)),
    Fin.ext (yS_q_mul hp hq hmk y.2)⟩, by simp [ZMod.card]⟩

private lemma ptauPQ_step (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (f : Bool) {y : ℕ} (hy : y ≤ 2 * m) :
    ptauPQ m k f (((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (y : ZMod (2 * m + 1))) =
      ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * ((T3 m y : ℕ) : ZMod (2 * m + 1)) := by
  rw [ptauPQ, pStepPQ, yS_q_mul hp hq hmk (by omega),
    add_comm (((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (y : ZMod (2 * m + 1)))]
  exact GS_congr hp hq hm3 hmk f hy

private lemma ptauPQ_iter (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (f : Bool) (t : ℕ) :
    (ptauPQ m k f)^[t] 0 =
      ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (((T3 m)^[t] 0 : ℕ) : ZMod (2 * m + 1)) := by
  have hm1 : 1 ≤ m := by omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ptauPQ_step hp hq hm3 hmk f (T3_iterate_le hm1 t)]

private lemma pBlockPQ_good (hp : (2 * m + 1).Prime) (hq : (2 * k + 1).Prime)
    (hm3 : 3 ≤ m) (hmk : m < k) (f : Bool)
    (hS : ¬ (2 * k + 1) ∣ ∑ y ∈ range (2 * m + 1), GS m k f y) : (pBlockPQ m k f).Good := by
  have hm1 : 1 ≤ m := by omega
  have horb : ∀ r : ZMod (2 * m + 1), ∃ t < 2 * m + 1, (ptauPQ m k f)^[t] 0 = r := by
    intro r
    obtain ⟨t, ht, hyt⟩ := T3_orbit hm1 (Nat.le_of_lt_succ (yS_lt r))
    exact ⟨t, ht, by rw [ptauPQ_iter hp hq hm3 hmk f, hyt, q_mul_yS hp hq hmk]⟩
  have hret : (ptauPQ m k f)^[2 * m + 1] 0 = 0 := by
    rw [ptauPQ_iter hp hq hm3 hmk f, T3_iterate_ret hm1]; simp
  have hdvd : 2 * m + 1 ∣ ∑ r : ZMod (2 * m + 1), pStepPQ m k f r :=
    Block.dvd_sum_of (B := pBlockPQ m k f) horb hret
  have hgcd : Nat.gcd (∑ r : ZMod (2 * m + 1), pStepPQ m k f r)
      ((2 * m + 1) * (2 * k + 1)) = 2 * m + 1 := by
    rw [sum_pStepPQ hp hq hmk] at hdvd ⊢
    have hSq : Nat.Coprime (∑ y ∈ range (2 * m + 1), GS m k f y) (2 * k + 1) :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hS).symm
    rw [Nat.Coprime.gcd_mul _ (coprime_pq hp hq hmk), Nat.gcd_eq_right hdvd,
      hSq.gcd_eq_one, mul_one]
  have hinj : Function.Injective (pStepPQ m k f) := by
    intro r r' h
    have hy := GS_inj hp hq hm3 hmk f (Nat.le_of_lt_succ (yS_lt r))
      (Nat.le_of_lt_succ (yS_lt r')) h
    have e1 := q_mul_yS hp hq hmk r
    have e2 := q_mul_yS hp hq hmk r'
    rw [hy] at e1
    exact e1.symm.trans e2
  refine ⟨fun r => Finset.mem_Icc.2 (GS_mem hp hq hm3 hmk f),
    hinj, horb, hret, hgcd⟩

end Blocks

end PrimePQ

open PrimePQ in
/-- **Main unified theorem for `7 ≤ p < q`.** For any pair of primes `p, q` with `7 ≤ p < q`,
the carousel tournament `T_{pq}` has a cyclic Hamilton cycle decomposition. -/
theorem exists_cyclic_ham_decomp_prime_mul (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp7 : 7 ≤ p) (hpq : p < q) :
    ∃ F : Set (Equiv.Perm (ZMod (p * q))), IsCyclicHamDecomp (p * q) F := by
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨k, rfl⟩ := hq.odd_of_ne_two (by omega)
  have hm3 : 3 ≤ m := by omega
  have hmk : m < k := by omega
  have hndpq : ¬ (2 * m + 1) ∣ 2 * k + 1 := fun hd =>
    absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (by omega)
  have hndqp : ¬ (2 * k + 1) ∣ 2 * m + 1 := fun hd =>
    absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd) (by omega)
  obtain ⟨e, he⟩ : ∃ e : Bool, ¬ (2 * m + 1) ∣ ∑ x ∈ range (2 * k + 1), GL m k e x := by
    by_cases h : (2 * m + 1) ∣ ∑ x ∈ range (2 * k + 1), GL m k false x
    · refine ⟨true, fun h' => ?_⟩
      rw [sum_GL_flip hm3 hmk] at h'
      exact hndpq ((Nat.dvd_add_right h).1 h')
    · exact ⟨false, h⟩
  obtain ⟨f, hf⟩ : ∃ f : Bool, ¬ (2 * k + 1) ∣ ∑ y ∈ range (2 * m + 1), GS m k f y := by
    by_cases h : (2 * k + 1) ∣ ∑ y ∈ range (2 * m + 1), GS m k false y
    · refine ⟨true, fun h' => ?_⟩
      rw [sum_GS_flip hp hq hm3 hmk] at h
      exact hndqp ((Nat.dvd_add_right h').1 h)
    · exact ⟨false, h⟩
  have : NeZero ((2 * m + 1) * (2 * k + 1)) := ⟨by nlinarith⟩
  refine exists_decomp_of_blocks
    (fun i : Bool => cond i (qBlockPQ m k e) (pBlockPQ m k f))
    (fun i => by cases i; exacts [pBlockPQ_good hp hq hm3 hmk f hf,
      qBlockPQ_good hp hq hm3 hmk e he]) ?_ ?_
  · intro a ha hcop
    rw [Finset.mem_Icc] at ha
    have hlim1 : ((2 * m + 1) * (2 * k + 1) - 1) / 2 = (2 * m + 1) * k + m := by
      have : (2 * m + 1) * (2 * k + 1) = 2 * ((2 * m + 1) * k + m) + 1 := by ring
      omega
    have hlim2 : ((2 * m + 1) * (2 * k + 1) - 1) / 2 = m * (2 * k + 1) + k := by
      have : (2 * m + 1) * (2 * k + 1) = 2 * (m * (2 * k + 1) + k) + 1 := by ring
      omega
    by_cases hpa : (2 * m + 1) ∣ a
    · obtain ⟨j, rfl⟩ := hpa
      have hj1 : 1 ≤ j := by
        rcases j with _ | j <;> omega
      have hjk : j ≤ k := by
        by_contra hlt
        have : (2 * m + 1) * (k + 1) ≤ (2 * m + 1) * j :=
          Nat.mul_le_mul_left _ (by omega)
        have : (2 * m + 1) * k + (2 * m + 1) ≤ (2 * m + 1) * j := by linarith
        omega
      obtain ⟨x, hx, hGx⟩ := GL_hit (m := m) (k := k) e hj1 hjk
      refine ⟨true, ((2 * m + 1 : ℕ) : ZMod (2 * k + 1)) * (x : ZMod (2 * k + 1)), ?_⟩
      change GL m k e (xL m k _) = _
      rw [xL_p_mul hp hq hmk (by omega), hGx]
    · have hqa : (2 * k + 1) ∣ a := by
        by_contra hqa
        exact hcop (Nat.Coprime.mul_right
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm
          ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqa).symm)
      obtain ⟨j, rfl⟩ := hqa
      have hj1 : 1 ≤ j := by
        rcases j with _ | j <;> omega
      have hjm : j ≤ m := by
        by_contra hlt
        have : (2 * k + 1) * (m + 1) ≤ (2 * k + 1) * j :=
          Nat.mul_le_mul_left _ (by omega)
        have : m * (2 * k + 1) + (2 * k + 1) ≤ (2 * k + 1) * j := by linarith
        omega
      obtain ⟨y, hy, hGy⟩ := GS_hit (m := m) (k := k) f hj1 hjm
      refine ⟨false, ((2 * k + 1 : ℕ) : ZMod (2 * m + 1)) * (y : ZMod (2 * m + 1)), ?_⟩
      change GS m k f (yS m k _) = _
      rw [yS_q_mul hp hq hmk (by omega), hGy]
  · rintro (_ | _) (_ | _) r r' h
    · rfl
    · change GS m k f (yS m k r) = GL m k e (xL m k r') at h
      exact (GL_ne_GS hp hq hm3 hmk e f (Nat.le_of_lt_succ (yS_lt r)) h.symm).elim
    · change GL m k e (xL m k r) = GS m k f (yS m k r') at h
      exact (GL_ne_GS hp hq hm3 hmk e f (Nat.le_of_lt_succ (yS_lt r')) h).elim
    · rfl

end AutoMath.OpenDiscovery
