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
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M004
open _root_.ExactOneCarryPascalClique

/-!
# Carry-in digit shift

When the last digits `u, u'` of `p * t + u` and `p * t' + u'` carry (`p ≤ u + u'`), the
remaining carries are those of `t + t' + 1` (carry-in one).

The proof of the main theorem does not use the theorems of this module. It uses the same
definition and the same shift from `M006`: `M006.carryCountIn` and `M006.carryCount_shift_carry`.
* `zk_self_compatible_step_high` in `Main.lean` calls the theorem of that name in `M007`, which
  applies `M006.self_compatible_clique_bound`; the proof of that bound uses the `M006` shift.
* `zk_step_high` in `Main.lean` applies the same bound directly, and reaches the `M006` shift
  also through `M008.zk_Qhi_pairwise`, `M008.zk_cross_fiber_sum`, `M009.zk_hiQuot_card_le` and
  `M010.zk_cross_fiber_shrunk`.

Only `M005` uses `carryCountIn` of this module.
-/

namespace CarryInShift

open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique
  (carryCount)
open ExactOneCarryPascalClique.Mod.M003.DigitShift
  (mod_pow_succ_shift)

/-- Carries at levels `1 ≤ i < B` when adding `a + b + 1` (carry-in one) in base `p`. -/
def carryCountIn (p B a b : ℕ) : ℕ :=
  ((Finset.Ico 1 B).filter fun i => p ^ i ≤ a % p ^ i + b % p ^ i + 1).card

/-- Level comparison with an incoming carry: `p ≤ w < 2p`. -/
theorem level_shift_carry {p X Q w : ℕ} (hw1 : p ≤ w) (hw2 : w < 2 * p) :
    p * Q ≤ p * X + w ↔ Q ≤ X + 1 := by
  constructor
  · intro h
    by_contra hlt
    have h1 : X + 2 ≤ Q := by omega
    have h2 : p * (X + 2) ≤ p * Q := Nat.mul_le_mul_left _ h1
    rw [mul_add] at h2
    omega
  · intro h
    have h2 : p * Q ≤ p * (X + 1) := Nat.mul_le_mul_left _ h
    rw [mul_add, mul_one] at h2
    omega

/-- **Carry-in shift.** If the last digits carry, the carry count is one plus the
carry-in-one carry count of the truncations. -/
theorem carryCount_shift_carry {p : ℕ} (hp : 0 < p) (k t t' u u' : ℕ) (hu1 : u < p)
    (hu2 : u' < p) (huu : p ≤ u + u') :
    carryCount p (k + 2) (p * t + u) (p * t' + u') = carryCountIn p (k + 1) t t' + 1 := by
  unfold carryCount carryCountIn
  have hsplit : Finset.Ico 1 (k + 2) = insert 1 (Finset.Ico 2 (k + 2)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h1 : p ^ 1 ≤ (p * t + u) % p ^ 1 + (p * t' + u') % p ^ 1 := by
    rw [pow_one, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hu1,
      Nat.mod_eq_of_lt hu2]
    exact huu
  rw [hsplit, Finset.filter_insert, if_pos h1, Finset.card_insert_of_notMem (by simp)]
  congr 1
  symm
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [mod_pow_succ_shift hp t u i hu1, mod_pow_succ_shift hp t' u' i hu2, pow_succ']
    have : p * (t % p ^ i) + u + (p * (t' % p ^ i) + u') =
        p * (t % p ^ i + t' % p ^ i) + (u + u') := by ring
    rw [this]
    exact (level_shift_carry huu (by omega)).2 hi.2
  · intro a _ b _ h
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [mod_pow_succ_shift hp t u i hu1, mod_pow_succ_shift hp t' u' i hu2, pow_succ'] at hj
    have : p * (t % p ^ i) + u + (p * (t' % p ^ i) + u') =
        p * (t % p ^ i + t' % p ^ i) + (u + u') := by ring
    rw [this] at hj
    have hlev := (level_shift_carry huu (by omega)).1 hj.2
    exact ⟨i, by simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, hlev⟩, rfl⟩

/-- A self-carry at the last digit forces the truncation to add carry-free with carry-in:
if `carries(t, t) = 1` and the last digit of `t` exceeds `h`, then `t / p + t / p + 1`
produces no carries. -/
theorem selfCompatible_high_truncation {p : ℕ} (hp : 0 < p) (hodd : 2 * ((p - 1) / 2) + 1 = p)
    (m t : ℕ) (hself : carryCount p (m + 2) t t = 1) (hhi : (p - 1) / 2 < t % p) :
    carryCountIn p (m + 1) (t / p) (t / p) = 0 := by
  have hs := carryCount_shift_carry hp m (t / p) (t / p) (t % p) (t % p)
    (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (by omega)
  rw [Nat.div_add_mod] at hs
  omega

end CarryInShift
