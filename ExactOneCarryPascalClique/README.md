# `ExactOneCarryPascalClique`: Pure-Kernel Lean 4 Formalization (Sharp bound for sets with exactly one base-p carry in every pairwise sum (p an odd prime))

This library is a standalone, pure-kernel Lean 4 (`v4.35.0`) formalization for `exact-one-carry-pascal-cliques`, packaged with a standalone Palomar Comparator specification (`Challenge.lean`, `Solution.lean`, `comparator.json`) and kernel-checked hypothesis-satisfiability and definition tests (`ExactOneCarryPascalClique/Sanity.lean`). `Challenge.lean` intentionally holds the `5` Palomar Comparator specification `sorry` placeholders (`5/5` total claims, `18` `.lean` files total), while `Solution.lean` and all audited implementation modules compile under default kernel limits, depend solely on Lean 4's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and use zero `sorry`, `admit`, custom `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `set_option maxHeartbeats`, `set_option maxRecDepth`, or `native_decide`.

**Coverage Summary:** **`5` of `5` (`100%`)** main results and **`5` of `5` (`100%`)** abstract claims (**`5` of `5` [`100%`] total compared claims**) are proved `exact` unconditionally in pure Lean 4 kernel:
- Main sharp exponential upper bound `|A| ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1` for every odd prime `p` and `k ≥ 1` (`exact_one_carry_pascal_clique_bound`).
- Universal exact attainment for every odd prime `p` and `k ≥ 1` (`sharpness_top_digit_family`, proved via the top-digit carry family construction).
- Mixed non-top-carry extremizer `{10, 11, 14, 18, 21}` at `(p, k) = (3, 3)` (`obstruction_non_top_carry_p3_k3`).
- Even-prime breakdown `{4, 5, 6}` at `p = 2, k = 3` (`necessity_even_prime_p2_exceeds_formula`).
- Composite-modulus divergence at `m = 9`, `k = 1` (`necessity_composite_m9_breaks_top_digit_family`): `{4, 5, 6, 7, 8}` still has one base-9 carry per pair (checked by hand, not in Lean) but fails the divisibility predicate `IsExactOnePascalClique 9 1` (`9 || C(a + b, a)`, since `9 ∤ C(10, 4) = 210`), showing that Kummer's carry characterization and the divisibility formulation diverge at composite moduli.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
