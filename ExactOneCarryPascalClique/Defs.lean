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
# Public Definitions (`ExactOneCarryPascalClique.Defs`)

Tactic-free public definitions matching `Challenge.lean` verbatim:
- `ExactPrimePowerDvd`: `p ∣ m ∧ ¬ (p ^ 2 ∣ m)`.
- `IsExactOnePascalClique`: subset `A ⊆ [0, p^k)` with `ExactPrimePowerDvd p (Nat.choose (a + b) a)`
  for all distinct `a, b ∈ A`.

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

end ExactOneCarryPascalClique
