import AutoMath.OpenDiscovery.AllOdd.SeedCheck

/-!
# Seed tables: the `9 q` exceptions `99, 117, 153, 171` (`q ≤ 19`)

Each table is checked by the fast checker `seedB` (`decide +kernel`), and gives `Inv_P(n)`
with prime-power spare-safety from a free anchor pair and a free spare `< 11` (`invP_of_seed`).
-/

namespace AutoMath.OpenDiscovery.AllOdd

open AutoMath.OpenDiscovery.SquareFree

/-- Seed table `D(99)`. -/
def seed99 : List (List ℕ) := [
    [21, 41, 6, 15, 24, 31, 43, 27, 18, 46, 36],
    [12, 30, 42, 48, 28, 45, 35, 9, 40, 49, 3],
    [44, 33, 22, 11, 17, 5, 16, 38, 39]]

theorem seed99_ok : SeedOK 99 seed99 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_99 : ∃ I : InvP 99, I.PowSafe :=
  invP_of_seed seed99_ok (u := 1) (v := 4) (by decide +kernel)

/-- Seed table `D(117)`. -/
def seed117 : List (List ℕ) := [
    [12, 49, 21, 45, 30, 15, 51, 9, 50, 18, 46, 54, 42],
    [27, 36, 37, 6, 47, 41, 43, 53, 24, 48, 33, 57, 3],
    [13, 8, 5, 34, 52, 39, 44, 26, 31]]

theorem seed117_ok : SeedOK 117 seed117 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_117 : ∃ I : InvP 117, I.PowSafe :=
  invP_of_seed seed117_ok (u := 1) (v := 4) (by decide +kernel)

/-- Seed table `D(153)`. -/
def seed153 : List (List ℕ) := [
    [33, 65, 12, 27, 76, 57, 21, 36, 67, 30, 49, 60, 62, 39, 24, 70, 54],
    [18, 48, 66, 61, 63, 6, 42, 53, 72, 69, 15, 47, 45, 9, 75, 5, 3],
    [34, 73, 46, 29, 51, 22, 56, 17, 68]]

theorem seed153_ok : SeedOK 153 seed153 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_153 : ∃ I : InvP 153, I.PowSafe :=
  invP_of_seed seed153_ok (u := 1) (v := 4) (by decide +kernel)

/-- Seed table `D(171)`. -/
def seed171 : List (List ℕ) := [
    [18, 35, 33, 12, 48, 84, 63, 42, 21, 74, 75, 70, 15, 9, 68, 24, 45, 78, 60],
    [39, 54, 55, 69, 71, 27, 67, 4, 6, 77, 59, 36, 72, 51, 30, 66, 83, 81, 3],
    [38, 76, 19, 61, 23, 57, 34, 53, 80]]

theorem seed171_ok : SeedOK 171 seed171 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_171 : ∃ I : InvP 171, I.PowSafe :=
  invP_of_seed seed171_ok (u := 1) (v := 5) (by decide +kernel)

end AutoMath.OpenDiscovery.AllOdd
