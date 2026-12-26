# Companion papers

One short note per settled conjecture, plus `00_Overview` (which has a table of all results). Each note states the conjecture, gives the proof, and points to its Lean file in `OEISConjectures/`.

- `*.tex`, `*.pdf`: the notes. Each one compiles on its own with `pdflatex` (run it twice).
- `src/`: the Python generator behind the per-entry notes (`python3 src/gen.py OUTDIR`). `00_Overview.tex` was edited by hand.
