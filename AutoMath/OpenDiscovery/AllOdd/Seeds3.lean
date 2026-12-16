import AutoMath.OpenDiscovery.AllOdd.SeedsIntro
import AutoMath.OpenDiscovery.AllOdd.SeedsC
import AutoMath.OpenDiscovery.AllOdd.SeedsNine
import AutoMath.OpenDiscovery.AllOdd.SeedsH1
import AutoMath.OpenDiscovery.AllOdd.SeedsH2
import AutoMath.OpenDiscovery.AllOdd.SeedsH3
import AutoMath.OpenDiscovery.AllOdd.SeedsH4
import AutoMath.OpenDiscovery.AllOdd.SeedsH5
import AutoMath.OpenDiscovery.AllOdd.SeedsH6
import AutoMath.OpenDiscovery.AllOdd.SeedsH7
import AutoMath.OpenDiscovery.AllOdd.SeedsH8
import AutoMath.OpenDiscovery.AllOdd.SeedsH9
import AutoMath.OpenDiscovery.AllOdd.SeedsH10

/-!
# Finite seeds for the classification of all odd orders

Every finite exception of the dispatcher is a decomposition table checked by the kernel with the
fast checker `seedB` (`SeedCheck.lean`), together with a free anchor pair `u, 2u` and a free
spare `v < 11` (so the invariant is spare-safe for every prime power `≥ 11`). The tables are split
over small files:

* `SeedsA` — the seeds `45, 63, 189` and the `W`-supply exceptions `75, 147, 135, 245`;
* `SeedsB`, `SeedsC` — the `W`-supply exceptions `375, 405, 567` and `1215`;
* `SeedsNine` — `9 q` for `q ≤ 19`: `99, 117, 153, 171`;
* `SeedsH1` – `SeedsH10` — the hole exceptions `225, 441, 675, 1089, 1125, 1225, 1323, 1521,
  2025, 2601, 3025, 3249, 4225, 4761, 5929`;
* `SeedsIntro` — `315 = 7 · 45`, `525 = 7 · 75`, `2625 = 7 · 375`, `735 = 5 · 147` and the
  square-free seed `D(35)` with a small spare.

This file only re-exports them.
-/
