# Sharp bound for sets with exactly one base-p carry in every pairwise sum (p an odd prime)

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
- `ExactOneCarryPascalClique/M001.lean`–`M011.lean` and `Main.lean`: Pure-kernel proofs of all `5` compared theorems (Kummer carry characterization, least-significant-digit fiber folding, self-compatible clique bound, pairwise carry-in-free digit folding, extremal rigidity witnesses, cross-fiber shrinkage, universal exact attainment constructed via the top-digit carry family, mixed `(3, 3)` extremizer, `p = 2` violation of the formula, and divergence of the divisibility and carry formulations at composite `m = 9`, `k = 1`, where `{4, 5, 6, 7, 8}` still has one base-9 carry per pair but fails the divisibility condition `9 || C(a + b, a)` since `9` does not divide `C(10, 4) = 210`).
- `ExactOneCarryPascalClique/Sanity.lean`: Affirmative and negative tests for both public definitions and hypothesis-satisfiability witnesses for both binder-bearing compared theorems.
- `ExactOneCarryPascalClique/Verify.lean`: `#check` and `#print axioms` audit on the `7` explicitly queried specification declarations (`2` specification definitions and `5` compared theorems), checking axioms for those `7` declarations and every helper declaration actually referenced in their proof terms.

## Building Locally

```bash
lake build
lake env lean ExactOneCarryPascalClique/Verify.lean
```

## Prior Work

Related background works logged in the companion archive (https://mathdiscoveries.org/results/exact-one-carry-pascal-cliques; abstracts or metadata checked unless noted, full texts unread where noted):

- **Ernst Eduard Kummer (1852),** *Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen*, J. Reine Angew. Math. 44, 93–146 — Classical carry theorem linking `v_p(C(a + b, a))` to base-`p` carries.
- **John M. Holte (1997),** *Asymptotic prime-power divisibility of binomial, generalized binomial, and multinomial coefficients* (`Zbl 0882.05009`) — Contextual background on asymptotic divisibility densities via Kummer's theorem (metadata checked, full text unread).
- **Mihai Prunescu (2022),** *Symmetries in the Pascal triangle: p-adic valuation, sign-reduction modulo p and the last non-zero digit* (`Zbl 1563.11077`) — Contextual background on `p`-adic valuation symmetries in Pascal's triangle (metadata checked, full text unread).
- **Evan M. O'Dorney (2024/2026),** *Even-carry polynomials and cohomology of line bundles on the incidence correspondence in positive characteristic* (`arXiv:2404.04166`) — Contextual background on base-`p` carry conditions in positive-characteristic incidence cohomology.
- **Andrew Granville (1997),** *Arithmetic properties of binomial coefficients I: Binomial coefficients modulo prime powers*, CMS Conf. Proc. 20, 253–276 (`Granville-1997-Kummer`) — Classical survey of Kummer and Lucas prime-power divisibility (metadata checked, full text unread).
- **Daniel Barbolosi and Peter J. Grabner (1996),** *Distribution des coefficients multinomiaux et q-binomiaux modulo p* (`Barbolosi-Grabner-1996`) — Contextual background on asymptotic/fractal distribution of `p`-adic valuations in Pascal's triangle (metadata checked, full text unread).
- **Michael J. Collins (2024),** *The combinatorics of Kummer's theorem on binomial coefficients*, Missouri J. Math. Sci. 36 (`Zbl 1542.05004`) — Contextual background on combinatorial proofs of Kummer's theorem (metadata checked, full text unread).
- **William B. Everett (2011),** *Subprime factorization and the numbers of binomial coefficients exactly divided by powers of a prime*, Integers 11, #A63 (`Zbl 1256.11003`) — Contextual background on row counts of binomial coefficients exactly divided by prime powers (metadata checked, full text unread).
- **Eric Rowland (2010),** *The number of nonzero binomial coefficients modulo p^alpha* (`arXiv:1001.1783`) — Contextual background on enumerating binomial coefficients with bounded `p`-adic valuation via base-`p` carries (metadata checked, full text unread).
- **Nat Sothanaphan (2026),** *Resolution of Erdős Problem #728: a writeup of Aristotle's Lean proof* (`arXiv:2601.07421`) — Contextual background on factorial divisibility.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
- Gi-Sang Cheon, Ji-Hwan Jung, Sergey Kitaev, Seyed Ahmad Mojallal, "Riordan graphs I: Structural properties" ([arXiv:1710.04604](https://arxiv.org/abs/1710.04604)).
