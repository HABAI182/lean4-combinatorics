# Lean 4 Formalizations of Classical Combinatorics & Graph Theory

Self-contained, kernel-verified Lean 4 (`v4.36.0` + Mathlib4) formalizations of landmark theorems in extremal combinatorics and graph theory that are not yet present in Mathlib4.

Every theorem compiles with **zero `sorry`**, **zero compiler/linter warnings**, and depends exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalized Theorems

| Module | Theorem | Reference | Articles | Lean 4 Source |
| --- | --- | --- | --- | --- |
| `AutoMath.BollobasTwoFamilies` | **Bollobás's Two Families Theorem (1965)**: $\sum_{i \in s} \binom{\vert{}A_i\vert{}+\vert{}B_i\vert{}}{\vert{}A_i\vert{}}^{-1} \le 1$ and uniform bound $\vert{}s\vert{} \le \binom{a+b}{a}$ | B. Bollobás, *Acta Math. Acad. Sci. Hungar.* **16** (1965), 447–452 ([doi:10.1007/BF01904851](https://doi.org/10.1007/BF01904851)) | [EN](articles/BollobasTwoFamilies.md) · [中文](articles/BollobasTwoFamilies_zh.md) | [Statement](AutoMath/BollobasTwoFamilies/Statement.lean) · [Solution](AutoMath/BollobasTwoFamilies/Solution.lean) |
| `AutoMath.OreDirac` | **Ore's Theorem (1960)** & **Dirac's Theorem (1952)**: every simple graph on $n \ge 3$ vertices with $\deg(u)+\deg(v) \ge n$ for all non-adjacent $u \neq v$ (in particular $2\deg(v) \ge n$) is Hamiltonian | Ø. Ore, *Amer. Math. Monthly* **67** (1960), 55 ([doi:10.2307/2308928](https://doi.org/10.2307/2308928)); G. A. Dirac, *Proc. LMS* **2** (1952), 69–81 ([doi:10.1112/plms/s3-2.1.69](https://doi.org/10.1112/plms/s3-2.1.69)) | [EN](articles/OreDirac.md) · [中文](articles/OreDirac_zh.md) | [Statement](AutoMath/OreDirac/Statement.lean) · [Solution](AutoMath/OreDirac/Solution.lean) |

## Reproducible Verification

```bash
lake exe cache get
lake build
```

## License

Apache-2.0
