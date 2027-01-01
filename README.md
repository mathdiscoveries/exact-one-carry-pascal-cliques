# Sharp bound for exactly-one-carry sets in odd prime base p

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/exact-one-carry-pascal-cliques
- **Toolchain:** `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0`)
- **Coverage:** **5 of 5 (100%)** compared theorems (**5 of 5** main results, **5 of 5** abstract claims), `7` axiom-audited specification declarations (`2` specification definitions + `5` compared theorems) in `ExactOneCarryPascalClique/Verify.lean`, `6` public kernel-checked tests and hypothesis-satisfiability witnesses in `ExactOneCarryPascalClique/Sanity.lean`, `0` `sorry` outside `Challenge.lean`, `0` `native_decide`; the `7` declarations queried in `ExactOneCarryPascalClique/Verify.lean` and every declaration their proof terms reference use only the standard Lean axioms `{propext, Classical.choice, Quot.sound}` (the five `sorry` placeholders in the statement-only `Challenge.lean` introduce `sorryAx` there and are not covered by this guarantee).
- **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Structure

- `Challenge.lean`: Standalone Palomar Comparator specification exposing `2` tactic-free public definitions (`ExactPrimePowerDvd`, `IsExactOnePascalClique`) and `5` compared theorems (`exact_one_carry_pascal_clique_bound`, `sharpness_top_digit_family`, `obstruction_non_top_carry_p3_k3`, `necessity_even_prime_p2_exceeds_formula`, `necessity_composite_m9_breaks_top_digit_family`).
- `Solution.lean`: Re-exports `ExactOneCarryPascalClique` with complete pure-kernel proofs matching `Challenge.lean` (`comparator.json`).
- `ExactOneCarryPascalClique/Defs.lean`: Tactic-free public definitions matching `Challenge.lean` verbatim.
- `ExactOneCarryPascalClique/M001.lean`–`M011.lean` and `Main.lean`: Pure-kernel proofs of all `5` compared theorems (Kummer carry characterization, least-significant-digit fiber folding, self-compatible clique bound, pairwise carry-in-free digit folding, extremal rigidity witnesses, cross-fiber shrinkage, universal exact attainment constructed via the top-digit carry family, mixed `(3, 3)` extremizer, `p = 2` violation of the formula, and divergence of the divisibility and carry formulations at composite `m = 9`, `k = 1`, where `{4, 5, 6, 7, 8}` still has one base-9 carry per pair (checked by hand, not in Lean) but fails the divisibility condition `9 || C(a + b, a)` since `9` does not divide `C(10, 4) = 210`). The proofs of the compared theorems do not use the theorems of `M004.lean` and `M005.lean`; the carry shift they need is in `M006.lean`.
- `ExactOneCarryPascalClique/Sanity.lean`: Affirmative and negative tests for both public definitions and hypothesis-satisfiability witnesses for both binder-bearing compared theorems.
- `ExactOneCarryPascalClique/Verify.lean`: `#check` and `#print axioms` audit on the `7` explicitly queried specification declarations (`2` specification definitions and `5` compared theorems), checking axioms for those `7` declarations and every helper declaration actually referenced in their proof terms.

## Building Locally

```bash
lake build
lake env lean ExactOneCarryPascalClique/Verify.lean
```

## Prior Work

Both principal proofs use this theorem, in the form Mathlib proves:

- **Ernst Eduard Kummer (1852),** *Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen*, J. Reine Angew. Math. 44, 93–146 (`doi:10.1515/crll.1852.44.93`) — Classical carry theorem: for a prime `p`, `v_p(C(a + b, a))` is the number of carries when `a` and `b` are added in base `p`. For the upper bound, `exactPrimePowerDvd_choose_iff` in `M001.lean` uses `Nat.factorization_choose'` to turn `p || C(a + b, a)` into exactly one carry. For the attainment, `exactPrimePowerDvd_of_top_carry` in `Main.lean` uses `Nat.Prime.emultiplicity_choose'` to get `p || C(a + b, a)` from the single carry at the top digit. The bound on the size of a set and its attainment are not in Kummer's paper (the passage with the theorem was read in the original, the rest of the paper was not).

Related background works logged in the companion archive (https://mathdiscoveries.org/results/exact-one-carry-pascal-cliques; abstracts or metadata checked unless noted, full texts unread where noted):

- **John M. Holte (1997),** *Asymptotic prime-power divisibility of binomial, generalized binomial, and multinomial coefficients* (`Zbl 0882.05009`) — Contextual background on asymptotic divisibility densities via Kummer's theorem (metadata checked, full text unread).
- **Mihai Prunescu (2022),** *Symmetries in the Pascal triangle: p-adic valuation, sign-reduction modulo p and the last non-zero digit* (`Zbl 1563.11077`) — Contextual background on `p`-adic valuation symmetries in Pascal's triangle (metadata checked, full text unread).
- **Evan M. O'Dorney (2024/2026),** *Even-carry polynomials and cohomology of line bundles on the incidence correspondence in positive characteristic* (`arXiv:2404.04166`) — Contextual background on base-`p` carry conditions in positive-characteristic incidence cohomology.
- **Andrew Granville (1997),** *Arithmetic properties of binomial coefficients I: Binomial coefficients modulo prime powers*, CMS Conf. Proc. 20, 253–276 (`Granville-1997-Kummer`) — Classical survey of Kummer and Lucas prime-power divisibility (metadata checked, full text unread).
- **Dominique Barbolosi and Peter J. Grabner (1996),** *Distribution des coefficients multinomiaux et q-binomiaux modulo p*, Indag. Math. (N.S.) 7, no. 2, 129–135 (`Zbl 0863.11009`, `doi:10.1016/0019-3577(96)85084-1`) — Contextual background: multinomial coefficients not divisible by `p` are asymptotically equidistributed among the nonzero residue classes modulo `p`, with an analogue for Gaussian binomials (zbMATH review read, full text unread).
- **Michael J. Collins (2024),** *The combinatorics of Kummer's theorem on binomial coefficients*, Missouri J. Math. Sci. 36 (`Zbl 1542.05004`) — Contextual background on combinatorial proofs of Kummer's theorem (metadata checked, full text unread).
- **William B. Everett (2011),** *Subprime factorization and the numbers of binomial coefficients exactly divided by powers of a prime*, Integers 11, #A63 (`Zbl 1256.11003`) — Contextual background on row counts of binomial coefficients exactly divided by prime powers (metadata checked, full text unread).
- **Eric Rowland (2010),** *The number of nonzero binomial coefficients modulo p^alpha* (`arXiv:1001.1783`) — Contextual background on enumerating binomial coefficients with bounded `p`-adic valuation via base-`p` carries (metadata checked, full text unread).
- **Nat Sothanaphan (2026),** *Resolution of Erdős Problem #728: a writeup of Aristotle's Lean proof* (`arXiv:2601.07421`) — Contextual background on factorial divisibility.
- Gi-Sang Cheon, Ji-Hwan Jung, Sergey Kitaev, Seyed Ahmad Mojallal, "Riordan graphs I: Structural properties" ([arXiv:1710.04604](https://arxiv.org/abs/1710.04604)) — Contextual background on clique numbers of a modulo-2 relative of the graph here. At `n >= 1` vertices, the io-decomposable Riordan graphs of Bell type have clique number `ceil(log_2 n) + 1`. That is a different graph, defined modulo 2, and a different count from the one here (the theorem was read, not the whole paper).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
