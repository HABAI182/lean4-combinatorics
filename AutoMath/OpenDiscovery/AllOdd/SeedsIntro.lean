import AutoMath.OpenDiscovery.AllOdd.SeedsA
import AutoMath.OpenDiscovery.AllOdd.SeedsB

/-!
# Small introductions on seeds

On top of the seeds `45, 75, 147, 375` the small introductions give `315 = 7 · 45`,
`525 = 7 · 75`, `2625 = 7 · 375` and `735 = 5 · 147`, and the square-free seed `D(35)` gets a
small spare (for `INTRO(3 ^ a)`, `a ≥ 3`).

## Main results

* `invP_315`, `invP_525`, `invP_2625`, `invP_735`, `invP_35`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open AutoMath.OpenDiscovery.SquareFree

/-- `315 = 7 · 45`: `INTRO(7)` on the seed `D(45)` (anchor `7`, class spare `1`). -/
theorem invP_315 : Nonempty (InvP (7 * 45)) := by
  have h := seed45_ok
  have hf : fold 45 (2 * 7) = 14 := fold_eq_self (by norm_num)
  exact invP_intro_seven_of (by decide) (by norm_num) (by norm_num) (seedDecomp 45 seed45 h)
    (u := 7) (v := 1) (seed_isFree h (by decide +kernel))
    (by rw [hf]; exact seed_isFree h (by decide +kernel)) (seed_isFree h (by decide +kernel))
    (by norm_num) (by rw [hf]; norm_num) (classOK_seven_of (r := 3) (by norm_num)
      (by decide +kernel))

/-- `525 = 7 · 75`: `INTRO(7)` on the seed `D(75)` (anchor `1`, class spare `4`). -/
theorem invP_525 : Nonempty (InvP (7 * 75)) := by
  have h := seed75_ok
  have hf : fold 75 (2 * 1) = 2 := fold_eq_self (by norm_num)
  exact invP_intro_seven_of (by decide) (by norm_num) (by norm_num) (seedDecomp 75 seed75 h)
    (u := 1) (v := 4) (seed_isFree h (by decide +kernel))
    (by rw [hf]; exact seed_isFree h (by decide +kernel)) (seed_isFree h (by decide +kernel))
    (by norm_num) (by rw [hf]; norm_num) (classOK_seven_of (r := 5) (by norm_num)
      (by decide +kernel))

/-- `2625 = 7 · 375`: `INTRO(7)` on the seed `D(375)` (anchor `1`, class spare `4`). -/
theorem invP_2625 : Nonempty (InvP (7 * 375)) := by
  have h := seed375_ok
  have hf : fold 375 (2 * 1) = 2 := fold_eq_self (by norm_num)
  exact invP_intro_seven_of (by decide) (by norm_num) (by norm_num) (seedDecomp 375 seed375 h)
    (u := 1) (v := 4) (seed_isFree h (by decide +kernel))
    (by rw [hf]; exact seed_isFree h (by decide +kernel)) (seed_isFree h (by decide +kernel))
    (by norm_num) (by rw [hf]; norm_num) (classOK_seven_of (r := 4) (by norm_num)
      (by decide +kernel))

/-- `735 = 5 · 147`: `INTRO(5)` on the seed `D(147)` (anchor `1`, class spare `8`, fourth
free row `4`). -/
theorem invP_735 : Nonempty (InvP (5 * 147)) := by
  have h := seed147_ok
  have hf : fold 147 (2 * 1) = 2 := fold_eq_self (by norm_num)
  exact invP_intro_five_of (by decide) (by norm_num) (by norm_num) (seedDecomp 147 seed147 h)
    (u := 1) (v := 8) (g := 4) (seed_isFree h (by decide +kernel))
    (by rw [hf]; exact seed_isFree h (by decide +kernel)) (seed_isFree h (by decide +kernel))
    (by norm_num) (by rw [hf]; norm_num) (classOK_five_of (r := 2) (by norm_num)
      (by decide +kernel)) (seed_isFree h (by decide +kernel)) (by norm_num)
    (by rw [hf]; norm_num) (by norm_num)

/-- The square-free seed `D(35)` with anchor `9` and spare `1`, as `Inv_P` with `PowSafe`
(for `INTRO(3 ^ a)`, `a ≥ 3`). -/
theorem invP_35 : ∃ I : InvP 35, I.PowSafe :=
  invP_of_seed (Ls := seed35) (u := 9) (v := 1) (by decide +kernel) (by decide +kernel)

end AutoMath.OpenDiscovery.AllOdd
