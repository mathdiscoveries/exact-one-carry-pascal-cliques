/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactOneCarryPascalClique.Defs
public import ExactOneCarryPascalClique.M001
public import ExactOneCarryPascalClique.M002
public import ExactOneCarryPascalClique.M003
public import ExactOneCarryPascalClique.M004
public import ExactOneCarryPascalClique.M005
public import ExactOneCarryPascalClique.M006
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M007
open _root_.ExactOneCarryPascalClique

/-!
# High-last-digit case `zk_self_compatible_step_high`

`M006.FiberBound.self_compatible_clique_bound` (lowest-digit fibers + fiber-sum inequality) is
already the full self-compatible clique bound.
Applied at length `m + 1`, it closes the high-last-digit branch of the self-compatible
induction step outright (the inductive hypothesis and `hH` are not needed).
-/

namespace SelfCompatLeaf

open ExactOneCarryPascalClique
open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique
  (carryCount)

/-- The private lemma `zk_self_compatible_step_high` of `Main.lean` has the same statement and
calls this theorem. -/
theorem zk_self_compatible_step_high (p m : ℕ) (hp : p.Prime) (hodd : Odd p) (hm : 1 ≤ m)
    (_ih : ∀ T : Finset ℕ, IsExactOnePascalClique p m T →
      (∀ t ∈ T, carryCount p (m + 1) t t = 1) →
      T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1))
    (T : Finset ℕ) (hT : IsExactOnePascalClique p (m + 1) T)
    (hself : ∀ t ∈ T, carryCount p (m + 1 + 1) t t = 1)
    (_hH : ∃ t ∈ T, (p - 1) / 2 < t % p) :
    T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m + 1 - 1) :=
  ExactOneCarryPascalClique.Mod.M006.FiberBound.self_compatible_clique_bound
    p (m + 1) hp hodd (by omega) T hT hself

end SelfCompatLeaf
