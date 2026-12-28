# Companion papers

Published on Zenodo as a preprint: doi [10.5281/zenodo.25705516](https://doi.org/10.5281/zenodo.25705516) (v1.0; all versions [10.5281/zenodo.25705515](https://doi.org/10.5281/zenodo.25705515)).

One short note per settled conjecture, plus `00_Overview` (which has a table of all results). Each note states the conjecture, gives the proof, and points to its Lean file in `OEISConjectures/`.

- `*.tex`, `*.pdf`: the notes. Each one compiles on its own with `pdflatex` (run it twice).
- `src/`: the Python generator behind the per-entry notes (`python3 src/gen.py OUTDIR`). OEIS entry names in the bibliographies come verbatim from `src/oeis_names.json` (fetched 26 Dec 2026). `00_Overview.tex` was edited by hand.

Revision of 26 Dec 2026: corrections after two independent readings and a second reading (attributions in A074766, A343974 and others; the A343974 mod-3 step; the scope of what A379288 proves without Hoft's theorem; trust-base wording for the `native_decide` notes; the remark about Mathlib's prime number theorem; verbatim OEIS titles).

Revision of 27 Dec 2026: every note now cites the repository at commit `e5d26b0` (dated 27 Dec). Also, the A056737/A382485 note is now unconditional. The prime-sum form of the prime number theorem is derived in Lean from Mathlib's prime number theorem, so the named hypothesis `PrimeSumPNT` is gone (overview table and conventions updated to match).

Revision of 28 Dec 2026: every note now cites the Lean code by its Zenodo software DOI (v1.0.0, 10.5281/zenodo.25704921), in place of the commit hash.
