# Zenodo DOI Minting & Release `v1.0.0` Checklist

> **Safety Gate**: No git tag or GitHub Release has been pushed automatically. Execute these steps only after final human review of `README.md`, `CITATION.cff`, `AUDIT.md`, and `paper/main.tex`.

## Step 1: Connect GitHub Repository to Zenodo
1. Log in to [https://zenodo.org](https://zenodo.org) using your GitHub account (`HABAI182`).
2. Navigate to **Account → GitHub** ([https://zenodo.org/account/settings/github/](https://zenodo.org/account/settings/github/)).
3. Click **Sync now** if `HABAI182/lean4-combinatorics` is not yet listed.
4. Flip the switch next to **`HABAI182/lean4-combinatorics`** to **ON** (this installs the Zenodo webhook).

## Step 2: Push Local Commits and Tag `v1.0.0`
From `D:\lean4-combinatorics` (verify `git status` is clean first):
```bash
git push origin main
git tag -a v1.0.0 -m "v1.0.0: Lean 4 formalization of cyclic Hamilton decompositions of carousel tournaments"
git push origin v1.0.0
```

## Step 3: Publish the GitHub Release (Triggers Zenodo DOI)
Either on GitHub Web UI (**Releases → Draft a new release → Choose tag `v1.0.0` → Publish release**) or via CLI:
```bash
gh release create v1.0.0 \
  --title "v1.0.0: Cyclic Hamilton Decompositions of Carousel Tournaments (Lean 4)" \
  --notes "Complete Lean 4 (v4.36.0 / Mathlib4) formalization proving non-existence for all odd prime powers T_{p^k} (k >= 2) and sporadic orders T_15, T_21, existence for all primes q >= 11 (T_{3q}) and q >= 7 (T_{5q}), exact minimality of n = 33, and zero-sorry standard-axiom verification."
```

## Step 4: Backfill the Minted Zenodo DOI
1. Wait ~1–2 minutes and refresh [https://zenodo.org/account/settings/github/](https://zenodo.org/account/settings/github/) to copy the minted DOI (e.g., `10.5281/zenodo.XXXXXXX`) and badge URL.
2. Replace `[DOI_PLACEHOLDER_AFTER_ZENODO]` in:
   - `README.md`
   - `CITATION.cff`
   - `paper/main.tex`
   - `outreach/email_to_2610_07102_authors.md`
   - `outreach/lean_zulip_post.md`
   - `outreach/cover_letter_jcd.md`
3. Commit and push the DOI backfill (`git commit -am "chore: record Zenodo DOI for v1.0.0"` && `git push origin main`).
