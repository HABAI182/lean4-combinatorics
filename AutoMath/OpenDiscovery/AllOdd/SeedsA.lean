import AutoMath.OpenDiscovery.AllOdd.SeedCheck

/-!
# Seed tables: the seeds `45, 63, 189` and the `W`-supply exceptions `75, 147, 135, 245`

Each table is checked by the fast checker `seedB` (`decide +kernel`), and gives `Inv_P(n)`
with prime-power spare-safety from a free anchor pair and a free spare `< 11` (`invP_of_seed`).
-/

namespace AutoMath.OpenDiscovery.AllOdd

open AutoMath.OpenDiscovery.SquareFree

/-- Seed table `D(45)`. -/
def seed45 : List (List ℕ) := [
    [5, 21, 6, 3, 17, 15, 10, 20, 2],
    [12, 4, 22, 18, 9]]

theorem seed45_ok : SeedOK 45 seed45 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_45 : ∃ I : InvP 45, I.PowSafe :=
  invP_of_seed seed45_ok (u := 7) (v := 1) (by decide +kernel)

/-- Seed table `D(63)`. -/
def seed63 : List (List ℕ) := [
    [14, 3, 4, 7, 21, 15, 6, 28, 19],
    [24, 12, 30, 20, 18, 9, 27]]

theorem seed63_ok : SeedOK 63 seed63 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_63 : ∃ I : InvP 63, I.PowSafe :=
  invP_of_seed seed63_ok (u := 1) (v := 5) (by decide +kernel)

/-- Seed table `D(189)`. -/
def seed189 : List (List ℕ) := [
    [6, 39, 9, 89, 27, 30, 3],
    [48, 81, 51, 82, 69, 72, 45],
    [90, 53, 93, 68, 83, 86, 87],
    [15, 25, 33, 36, 44, 12, 94],
    [57, 11, 75, 78, 65, 54, 73],
    [91, 35, 67, 38, 56, 74, 18, 77, 21, 80, 24, 42, 60, 4, 63, 7, 66, 84, 28, 46, 88, 49, 10,
      52, 70, 14, 32]]

theorem seed189_ok : SeedOK 189 seed189 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_189 : ∃ I : InvP 189, I.PowSafe :=
  invP_of_seed seed189_ok (u := 1) (v := 5) (by decide +kernel)

/-- Seed table `D(75)`. -/
def seed75 : List (List ℕ) := [
    [36, 9, 10, 30, 3, 29, 24, 19, 23, 18, 13, 17, 12, 32, 33, 6, 26, 27, 11, 20, 21, 22, 28,
      15, 16],
    [25, 37, 34],
    [5, 35, 14]]

theorem seed75_ok : SeedOK 75 seed75 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_75 : ∃ I : InvP 75, I.PowSafe :=
  invP_of_seed seed75_ok (u := 1) (v := 4) (by decide +kernel)

/-- Seed table `D(147)`. -/
def seed147 : List (List ℕ) := [
    [72, 21, 22, 66, 15, 16, 60, 9, 59, 54, 3, 53, 48, 43, 47, 42, 37, 41, 36, 31, 35, 30, 25,
      29, 24, 19, 69, 18, 62, 63, 12, 56, 57, 6, 50, 51, 23, 44, 45, 46, 38, 39, 40, 32, 33, 34,
      52, 27, 28],
    [7, 49, 73],
    [70, 67, 64],
    [14, 71, 68]]

theorem seed147_ok : SeedOK 147 seed147 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_147 : ∃ I : InvP 147, I.PowSafe :=
  invP_of_seed seed147_ok (u := 1) (v := 4) (by decide +kernel)

/-- Seed table `D(135)`. -/
def seed135 : List (List ℕ) := [
    [65, 41, 29, 5, 30, 55, 31, 19, 11, 20, 45, 21, 9, 44, 10, 35, 60, 26, 34, 49, 25, 50, 59,
      51, 39, 15, 40],
    [6, 36, 66, 61, 46],
    [12, 27, 42, 57, 67],
    [3, 18, 33, 48, 58],
    [63, 53, 43, 38, 23],
    [24, 54, 64, 4, 14]]

theorem seed135_ok : SeedOK 135 seed135 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_135 : ∃ I : InvP 135, I.PowSafe :=
  invP_of_seed seed135_ok (u := 1) (v := 7) (by decide +kernel)

/-- Seed table `D(245)`. -/
def seed245 : List (List ℕ) := [
    [5, 74, 50, 70, 46, 120, 64, 40, 11, 36, 105, 54, 30, 99, 26, 95, 71, 20, 89, 16, 85, 61,
      10, 79, 55, 75, 51, 44, 69, 45, 65, 41, 110, 59, 35, 6, 31, 100, 109, 25, 94, 119, 90,
      115, 15, 84, 60, 80, 56],
    [21, 91, 121, 116, 111],
    [7, 42, 77, 112, 122],
    [28, 63, 98, 118, 108],
    [14, 49, 114, 104, 39]]

theorem seed245_ok : SeedOK 245 seed245 := seedOK_of_seedB (by decide +kernel)

theorem seedBase_245 : ∃ I : InvP 245, I.PowSafe :=
  invP_of_seed seed245_ok (u := 1) (v := 3) (by decide +kernel)

end AutoMath.OpenDiscovery.AllOdd
