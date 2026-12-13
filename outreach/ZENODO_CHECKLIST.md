# Zenodo DOI Record & Release `v1.0.0` Log (COMPLETED)

- **GitHub Release**: https://github.com/HABAI182/lean4-combinatorics/releases/tag/v1.0.0
- **Zenodo Version DOI (`v1.0.0`)**: [`10.5281/zenodo.25159877`](https://doi.org/10.5281/zenodo.25159877)
- **Zenodo Concept DOI (all versions)**: [`10.5281/zenodo.25159876`](https://doi.org/10.5281/zenodo.25159876)
- **Zenodo Webhook**: Active on `HABAI182/lean4-combinatorics` (`release` events)
- **Backfill Commit**: `f0e1c14` (updated `README.md`, `CITATION.cff`, `paper/main.tex`, `paper/main.pdf`, and all drafts in `outreach/`)

## Future Release Reference (`v1.1.0` etc.)

If you publish a future release on `HABAI182/lean4-combinatorics`:

```bash
git tag -a v1.1.0 -m "v1.1.0: ..."
git push origin v1.1.0
gh release create v1.1.0 --repo HABAI182/lean4-combinatorics --title "v1.1.0: ..." --notes "..."
```

Zenodo will automatically archive the new release under Concept DOI `10.5281/zenodo.25159876` and mint a new version-specific DOI.
