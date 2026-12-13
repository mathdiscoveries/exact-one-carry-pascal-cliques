/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactOneCarryPascalClique

import Mathlib.Tactic

/-!
# Kernel-Checked Hypothesis-Satisfiability Witnesses and Definition Tests (`ExactOneCarryPascalClique.Sanity`)

Provides:
1. Affirmative and negative tests for both public definitions in `Challenge.lean`
   (`ExactPrimePowerDvd`, `IsExactOnePascalClique`);
2. Constructive hypothesis-satisfiability witnesses (`∃ ..., True`) for every binder-bearing compared
   theorem in `Challenge.lean` (both binder-bearing theorems `exact_one_carry_pascal_clique_bound`
   and `sharpness_top_digit_family`; the remaining three theorems are zero-leading-binder closed
   propositions).

Zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ExactOneCarryPascalClique.Sanity

open ExactOneCarryPascalClique

/-! ## 1. Affirmative & Negative Definition Tests (All 2 Public Definitions) -/

-- 1. ExactPrimePowerDvd
theorem exactPrimePowerDvd_pos : ExactPrimePowerDvd 3 6 := by
  refine ⟨by decide, by decide⟩

theorem exactPrimePowerDvd_neg : ¬ ExactPrimePowerDvd 3 9 := by
  intro h
  exact absurd (by decide : 3 ^ 2 ∣ 9) h.2

-- 2. IsExactOnePascalClique
theorem isExactOnePascalClique_pos : IsExactOnePascalClique 3 1 ({1, 2} : Finset ℕ) := by
  refine ⟨by decide, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals first | exact absurd rfl hab | exact ⟨by decide, by decide⟩

theorem isExactOnePascalClique_neg : ¬ IsExactOnePascalClique 3 1 ({0, 1} : Finset ℕ) := by
  intro h
  have h01 : ExactPrimePowerDvd 3 (Nat.choose (0 + 1) 0) :=
    h.2 0 (by decide) 1 (by decide) (by decide)
  exact absurd h01.1 (by decide)

/-! ## 2. Hypothesis-Satisfiability Witnesses for Both Binder-Bearing Compared Theorems -/

-- [C01] exact_one_carry_pascal_clique_bound
theorem exact_one_carry_pascal_clique_bound_nonvacuous :
    ∃ (p k : ℕ) (_ : p.Prime) (_ : Odd p) (_ : 1 ≤ k)
      (A : Finset ℕ) (_ : IsExactOnePascalClique p k A), True :=
  ⟨3, 1, by decide, ⟨1, by omega⟩, le_rfl, {1, 2}, isExactOnePascalClique_pos, trivial⟩

-- [C02] sharpness_top_digit_family
theorem sharpness_top_digit_family_nonvacuous :
    ∃ (p k : ℕ) (_ : p.Prime) (_ : Odd p) (_ : 1 ≤ k), True :=
  ⟨3, 1, by decide, ⟨1, by omega⟩, le_rfl, trivial⟩

end ExactOneCarryPascalClique.Sanity
