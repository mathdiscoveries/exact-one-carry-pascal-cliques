/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactOneCarryPascalClique

/-!
# Implementation Axiom Audit for `ExactOneCarryPascalClique`

Audits the 7 top-level specification declarations — the 2 specification definitions
in `ExactOneCarryPascalClique.Defs` (`ExactPrimePowerDvd`, `IsExactOnePascalClique`)
and the 5 compared theorems in `ExactOneCarryPascalClique.Main` declared in
`Challenge.lean` — via `#check` and `#print axioms`. Internal helper modules and
definitions (`M001`–`M011`, e.g. `carryCount`, `bigDigits`) are verified transitively
through the axioms of the 5 compared theorems rather than queried individually.
Generated and checked by AI systems.
-/

#check @ExactOneCarryPascalClique.ExactPrimePowerDvd
#print axioms ExactOneCarryPascalClique.ExactPrimePowerDvd
#check @ExactOneCarryPascalClique.IsExactOnePascalClique
#print axioms ExactOneCarryPascalClique.IsExactOnePascalClique

#check @ExactOneCarryPascalClique.exact_one_carry_pascal_clique_bound
#print axioms ExactOneCarryPascalClique.exact_one_carry_pascal_clique_bound
#check @ExactOneCarryPascalClique.sharpness_top_digit_family
#print axioms ExactOneCarryPascalClique.sharpness_top_digit_family
#check @ExactOneCarryPascalClique.obstruction_non_top_carry_p3_k3
#print axioms ExactOneCarryPascalClique.obstruction_non_top_carry_p3_k3
#check @ExactOneCarryPascalClique.necessity_even_prime_p2_exceeds_formula
#print axioms ExactOneCarryPascalClique.necessity_even_prime_p2_exceeds_formula
#check @ExactOneCarryPascalClique.necessity_composite_m9_breaks_top_digit_family
#print axioms ExactOneCarryPascalClique.necessity_composite_m9_breaks_top_digit_family
