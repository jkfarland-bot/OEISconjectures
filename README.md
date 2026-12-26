# OEIS conjectures, settled and formalized in Lean 4

This repository collects open conjectures from the [OEIS](https://oeis.org) that were settled during the
Goldbach research project of Joseph S. Farland (December 2026), each with a Lean 4 formalization
built on Mathlib.

Proofs were found with AI assistance (Claude) and are formalized here so that each claim can be checked
by the Lean kernel. Nothing here has been submitted to the OEIS yet.

## Status

| OEIS | Conjecture (short form) | Lean file | Main theorem | Status |
|---|---|---|---|---|
| [A270361](https://oeis.org/A270361) | at most one odd prime `q < p` with `pq - 1` a square | `A270361.lean` | `A270361.unique_q` | proved, standard axioms |
| [A274010](https://oeis.org/A274010) | Stechkin function `a(n) = τ(n) + τ(n-1) - 2` | `A274010.lean` | `A274010.a_eq` | proved, standard axioms |
| [A343974](https://oeis.org/A343974) | `k ≡ 2 (mod 6)`, `k - 3` not prime ⇒ `k` in the sequence (one inclusion of Pfoertner's formula) | `A343974.lean` | `A343974.mem_of_mod_six` | half proved, standard axioms |
| [A379288](https://oeis.org/A379288) | Pol's 2-dense sublist conjectures: A379288 Conj. 2, 3, 4; A239657; A243982 | `A379288.lean` | `heads_eq_row`, `conj4`, `a239657`, `a243982` | proved, standard axioms |
| [A394399](https://oeis.org/A394399) | twin-prime averages with `gcd(k, σ(k)) = 3` are `2m²` | `A394399.lean` | `A394399.twice_square` | proved, standard axioms |

More entries are being added (see the open pull request).

## Conventions

* Each file starts with the OEIS statement, a short human proof, and the source of the proof in the project notes.
* Where a proof uses a published explicit estimate (for example Dusart's bounds for the `n`-th prime), the estimate is
  stated as a named `Prop` and passed as an explicit hypothesis. It is never added as an axiom.
* Large finite checks use `native_decide` on a checker that is proved sound in Lean; this is listed per theorem.

## Build

Lean `v4.38.0-rc2` with Mathlib `e7d43ba` (same pins as the project's other Lean repositories):

```
lake exe cache get
lake build
```

## License

Apache 2.0, see `LICENSE`.
