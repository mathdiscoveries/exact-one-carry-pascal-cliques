/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Palomar Challenge: Sharp bound for sets with exactly one base-p carry in every pairwise sum (p an odd prime)

Standalone Palomar Comparator specification (`comparator.json`) for
`ExactOneCarryPascalClique`. Exposes two tactic-free public definitions
(`ExactPrimePowerDvd`, `IsExactOnePascalClique`) and all 5 compared
theorem statements (the sharp `((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1`
bound for odd primes `p` and `k ≥ 1`, universal exact attainment of the bound,
mixed non-top-carry extremizer at `(p, k) = (3, 3)`, failure of the formula
at `p = 2, k = 3`, and failure of the top-digit family at composite `m = 9`)
with `sorry` proofs; `Solution.lean` re-exports the complete pure-kernel
proofs from `ExactOneCarryPascalClique`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ExactOneCarryPascalClique

/-- `p` exactly divides `m` (`p ‖ m`): `p ∣ m` and `¬ (p ^ 2 ∣ m)`. -/
def ExactPrimePowerDvd (p m : ℕ) : Prop :=
  p ∣ m ∧ ¬ (p ^ 2 ∣ m)

/-- A subset `A ⊆ {0, …, p^k - 1}` such that every pair of distinct elements `a ≠ b` in `A`
satisfies `p ‖ C(a + b, a)`. -/
def IsExactOnePascalClique (p k : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a < p ^ k) ∧
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ExactPrimePowerDvd p (Nat.choose (a + b) a))

/-- Main theorem: for every odd prime `p` and every `k ≥ 1`, every subset `A ⊆ [0, p^k)` whose
distinct pairs satisfy `p ‖ C(a + b, a)` has cardinality at most
`((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1`. -/
theorem exact_one_carry_pascal_clique_bound (p k : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hk : 1 ≤ k) (A : Finset ℕ) (hA : IsExactOnePascalClique p k A) :
    A.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1 := by
  sorry

/-- Universal exact attainment: for every odd prime `p` and `k ≥ 1`, there exists an exact-1 Pascal
clique in `[0, p^k)` of exact cardinality `((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1`
(constructed in the proof via the top-digit carry family). -/
theorem sharpness_top_digit_family (p k : ℕ) (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    ∃ A : Finset ℕ,
      A.card = ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1 ∧ IsExactOnePascalClique p k A := by
  sorry

/-- Structural obstruction: at `(p, k) = (3, 3)`, `{10, 11, 14, 18, 21}` is an exact-1 Pascal
clique of maximum cardinality `5` with three elements `< 18`. -/
theorem obstruction_non_top_carry_p3_k3 :
    ({10, 11, 14, 18, 21} : Finset ℕ).card = 5 ∧
      IsExactOnePascalClique 3 3 {10, 11, 14, 18, 21} ∧
      (({10, 11, 14, 18, 21} : Finset ℕ).filter (fun x => x < 18)).card = 3 := by
  sorry

/-- Necessity of oddness: for `p = 2` and `k = 3`, `{4, 5, 6}` is an exact-1 Pascal clique whose
cardinality `3` strictly exceeds `((2 - 1) / 2) * ((2 + 1) / 2) ^ (3 - 1) + 1 = 1`. -/
theorem necessity_even_prime_p2_exceeds_formula :
    IsExactOnePascalClique 2 3 {4, 5, 6} ∧
      ((2 - 1) / 2) * ((2 + 1) / 2) ^ (3 - 1) + 1 < ({4, 5, 6} : Finset ℕ).card := by
  sorry

/-- Failure of the top-digit construction at composite modulus `m = 9`, `k = 1`:
`{4, 5, 6, 7, 8}` fails `IsExactOnePascalClique 9 1` (leaving open whether another
family attains the bound formula at composite moduli). -/
theorem necessity_composite_m9_breaks_top_digit_family :
    ¬ IsExactOnePascalClique 9 1 {4, 5, 6, 7, 8} := by
  sorry

end ExactOneCarryPascalClique
