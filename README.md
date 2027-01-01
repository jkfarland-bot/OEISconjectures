# OEIS conjectures, settled and formalized in Lean 4

This repository collects open conjectures from the [OEIS](https://oeis.org) that were settled during the
Goldbach research project of Joseph S. Farland (December 2026), each with a Lean 4 formalization
built on Mathlib.

Proofs were found with AI assistance (Claude) and are formalized here so that each claim can be checked
by the Lean kernel. Nothing here has been submitted to the OEIS yet.

## Status

| OEIS | Conjecture (short form) | Lean file | Main theorem | Status |
|---|---|---|---|---|
| [A033955](https://oeis.org/A033955) | `prime(n) < a(n)` for `n > 6` (three primes in `(p/2, 2p/3)`) | `A033955.lean` | `A033955.a_gt_prime` | proved under `SchoenfeldGap` + `native_decide` |
| [A056737](https://oeis.org/A056737) | Tooth: average order `k n / log n` with `k ≈ 1.7`; here `k = ζ(2) = π²/6` | `A056737.lean` | `A056737.a056737_average` | proved, standard axioms (prime-sum PNT derived from Mathlib's PNT) |
| [A062854](https://oeis.org/A062854) | `a(n) > n / log n` for `n ≥ 3` (new products in the multiplication table) | `A062854.lean` | `A062854.a_gt` | proved under `DusartPiLower` + `native_decide` |
| [A071561](https://oeis.org/A071561) | conjectured `lim a(n)/n = 4/3` is **false**: the limit is `1` | `A071561.lean` | `tendsto_a_div`, `limit_ne` | disproved under `ErdosMultTable` (Erdős 1955) |
| [A074766](https://oeis.org/A074766) | W. D. Sand's inequality for consecutive primes | `A074766.lean` | `A074766.lt` | proved under Dusart 1999 bounds + `native_decide` |
| [A077510](https://oeis.org/A077510) | next prime after `k` is at most `k + π(k)` | `A077510.lean` | `A077510.next_prime_le` | proved under `DusartGap2010`, `RosserSchoenfeldPi` + `native_decide` |
| [A127925](https://oeis.org/A127925) | Ordowski's characterization and conjecture | `A127925.lean` | `ordowski_E`, `ordowski_C` | proved under Dusart π bounds + `native_decide` |
| [A208895](https://oeis.org/A208895) | Neri: `a(n) = n Σ_{d∣2n} d² μ(2n/d) / 3` | `A208895.lean` | `A208895.neri` | proved from Tóth's theorem (named hypothesis `TothFormula`) |
| [A248183](https://oeis.org/A248183) | `a(n) = ⌊√(n²/2 + 1) - 1/2⌋` | `A248183.lean` | `A248183.a_eq` | proved, standard axioms |
| [A248186](https://oeis.org/A248186) | `a(n) = ⌊r n + r²/n - 1⌋`, `r = 3^(-1/3)` | `A248186.lean` | `A248186.a_eq` | proved, standard axioms |
| [A248231](https://oeis.org/A248231) | `a(n) = ⌊√(n²/2 - 1) + 1/2⌋` (ζ(5) tail) | `A248231.lean` | `A248231.a_eq` | proved, standard axioms |
| [A257007](https://oeis.org/A257007) | Zagier-reduced forms of disc. `n² - 4` = `½ Σ τ(k(n-k) - 1)` | `A257007.lean` | `A257007.a257007` | proved, standard axioms |
| [A257008](https://oeis.org/A257008) | Zagier-reduced forms of disc. `n² + 4` = `½ Σ τ(k(n-k) + 1)` | `A257007.lean` | `A257007.a257008` | proved, standard axioms |
| [A269043](https://oeis.org/A269043) | some `prime(n+k) + prime(n-k)` repeats, `n > 3` | `A269043.lean` | `A269043.exists_repeat` | proved under Dusart 1999 bounds + `native_decide` |
| [A270361](https://oeis.org/A270361) | at most one odd prime `q < p` with `pq - 1` a square | `A270361.lean` | `A270361.unique_q` | proved, standard axioms |
| [A274010](https://oeis.org/A274010) | Stechkin function `a(n) = τ(n) + τ(n-1) - 2` | `A274010.lean` | `A274010.a_eq` | proved, standard axioms |
| [A288966](https://oeis.org/A288966) | HyperbolaTiles count `a(n) = n + lpf(n) - n/lpf(n) - 1` | `A288966.lean` | `A288966.tiles_eq` | proved, standard axioms (program transcribed in Lean) |
| [A343974](https://oeis.org/A343974) | `k ≡ 2 (mod 6)`, `k - 3` not prime ⇒ `k` in the sequence (one inclusion of the conjectured description) | `A343974.lean` | `A343974.mem_of_mod_six` | half proved, standard axioms |
| [A379288](https://oeis.org/A379288) | Pol's 2-dense sublist conjectures: A379288 Conj. 2, 3, 4; A239657 (with Sylvester's classical theorem); A243982, A237271 Conj. 2–3, A239663 Conj. 3–4 follow with Hoft's unformalized proof of A379288 Conj. 1 | `A379288.lean` | `heads_eq_row`, `conj4`, `a239657`, `a243982` | proved, standard axioms (the Hoft-dependent part is not formalized) |
| [A382485](https://oeis.org/A382485) | Tooth: average order `k n / log n` with `k ≈ 1.2`; here `k = ζ(3)` | `A056737.lean` | `A056737.a382485_average` | proved, standard axioms |
| [A394399](https://oeis.org/A394399) | twin-prime averages with `gcd(k, σ(k)) = 3` are `2m²` | `A394399.lean` | `A394399.twice_square` | proved, standard axioms |
| [A223211](https://oeis.org/A223211) | Hardin: `a(n) = 2*a(n-1) + 4*a(n-2)` (n X 1 graph-colouring arrays) | `Hardin/A223211.lean` | `A223211.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223212](https://oeis.org/A223212) | Hardin: `a(n) = 6*a(n-1) +9*a(n-2)` (n X 2 graph-colouring arrays) | `Hardin/A223212.lean` | `A223212.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223240](https://oeis.org/A223240) | Hardin: `a(n) = a(n-1) + 6*a(n-2)` (n X 1 graph-colouring arrays) | `Hardin/A223240.lean` | `A223240.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223241](https://oeis.org/A223241) | Hardin: `a(n) = 7*a(n-1) - 4*a(n-2)` (n X 2 graph-colouring arrays) | `Hardin/A223241.lean` | `A223241.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223249](https://oeis.org/A223249) | Hardin: `a(n) = 5*a(n-1) - 2*a(n-2)` (n X 2 graph-colouring arrays) | `Hardin/A223249.lean` | `A223249.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223250](https://oeis.org/A223250) | Hardin: `a(n) = 2*a(n-1) +75*a(n-2) -126*a(n-3) -70*a(n-4) +48*a(n-5)` (n X 3 graph-colouring arrays) | `Hardin/A223250.lean` | `A223250.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223290](https://oeis.org/A223290) | Hardin: `a(n) = a(n-1) + 8*a(n-2)` (n X 1 graph-colouring arrays) | `Hardin/A223290.lean` | `A223290.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223291](https://oeis.org/A223291) | Hardin: `a(n) = 9*a(n-1) - 6*a(n-2)` (n X 2 graph-colouring arrays) | `Hardin/A223291.lean` | `A223291.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223299](https://oeis.org/A223299) | Hardin: `a(n) = 11*a(n-1) - 12*a(n-2)` (n X 2 graph-colouring arrays) | `Hardin/A223299.lean` | `A223299.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223337](https://oeis.org/A223337) | Hardin: `a(n) = 4*a(n-1) + 4*a(n-2) - 8*a(n-3)` (n X 1 graph-colouring arrays) | `Hardin/A223337.lean` | `A223337.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223363](https://oeis.org/A223363) | Hardin: `a(n) = 6*a(n-1) - 4*a(n-2) - 8*a(n-3)` (n X 1 graph-colouring arrays) | `Hardin/A223363.lean` | `A223363.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223372](https://oeis.org/A223372) | Hardin: `a(n) = 8*a(n-2) for n>3` (n X 1 graph-colouring arrays) | `Hardin/A223372.lean` | `A223372.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223373](https://oeis.org/A223373) | Hardin: `a(n) = 7*a(n-1) - 4*a(n-2)` (n X 2 graph-colouring arrays) | `Hardin/A223373.lean` | `A223373.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223395](https://oeis.org/A223395) | Hardin: `a(n) = 3*a(n-1) + 2*a(n-2) - 4*a(n-3)` (n X 1 graph-colouring arrays) | `Hardin/A223395.lean` | `A223395.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223408](https://oeis.org/A223408) | Hardin: `a(n) = 9*a(n-2) - 12*a(n-4) + 4*a(n-6)` (n X 1 graph-colouring arrays) | `Hardin/A223408.lean` | `A223408.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223409](https://oeis.org/A223409) | Hardin: `a(n) = 9*a(n-1) - 17*a(n-2) - 10*a(n-3) + 26*a(n-4) + 10*a(n-5)` (n X 2 graph-colouring arrays) | `Hardin/A223409.lean` | `A223409.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223417](https://oeis.org/A223417) | Hardin: `a(n) = 4*a(n-2) for n>3` (n X 1 graph-colouring arrays) | `Hardin/A223417.lean` | `A223417.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |
| [A223425](https://oeis.org/A223425) | Hardin: `a(n) = 14*a(n-2) - 49*a(n-4) + 49*a(n-6) for n>7` (n X 1 graph-colouring arrays) | `Hardin/A223425.lean` | `A223425.a_rec` | proved, standard axioms + one `native_decide` (`cert_ok`) |

All conjectures from the project notes are now in the table.

## Hardin's graph-colouring recurrences

`Hardin/Basic.lean` proves the general step for R. H. Hardin's "Empirical" recurrences for arrays
whose horizontal and vertical neighbours are adjacent in a graph: the vector of first-row counts is
moved by a linear step, so if the conjectured recurrence holds for the whole vector at one index it
holds at every later index (`Hardin.recurrence_of_residual`, standard axioms). Each entry file
checks that one vector residual by `native_decide` on a memoised computation proved equal to it,
and checks its first six terms against the entry (`a_values`). Pilot of 18 entries (all proved
graph-colouring entries with at most 130 candidate rows); the project's pipeline has 125 such
recurrences proved outside Lean.

## Conventions

* Each file starts with the OEIS statement, a short human proof, and the source of the proof in the project notes.
* Where a proof uses a published explicit estimate (for example Dusart's bounds for the `n`-th prime), the estimate is
  stated as a named `Prop` and passed as an explicit hypothesis. It is never added as an axiom.
* Large finite checks use `native_decide` on a checker that is proved sound in Lean; this is listed per theorem.

## Citation

Software v1.0.0 is archived on Zenodo: doi [10.5281/zenodo.25704921](https://doi.org/10.5281/zenodo.25704921) (all versions: [10.5281/zenodo.25704920](https://doi.org/10.5281/zenodo.25704920)).

The companion notes in [`papers/`](papers/) are published as a preprint on Zenodo: doi [10.5281/zenodo.25705516](https://doi.org/10.5281/zenodo.25705516) (v1.0; all versions: [10.5281/zenodo.25705515](https://doi.org/10.5281/zenodo.25705515)).

## Build

Lean `v4.38.0-rc2` with Mathlib `e7d43ba` (same pins as the project's other Lean repositories):

```
lake exe cache get
lake build
```

## License

Apache 2.0, see `LICENSE`.

## Companion papers

The folder [`papers/`](papers/) holds a short LaTeX note (with PDF) for each entry, and an overview, ready to be uploaded together as one Zenodo record.
