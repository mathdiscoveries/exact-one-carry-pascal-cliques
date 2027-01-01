/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactOneCarryPascalClique.Defs
public import ExactOneCarryPascalClique.M001
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M002
open _root_.ExactOneCarryPascalClique

/-!
# Digit relaxation of the exact-one-carry condition

Exactly one carry at levels `1, …, k` in the base-`p` addition of `a` and `b` (`p ≥ 2`)
implies that there is exactly one digit position `i < k` with `digit_i(a) + digit_i(b) ≥ p`.
The proof of the main theorem does not go through this reduction to digit vectors. From this
module it uses only `mod_pow_succ_eq`, in `M009.zk_carryIn_self_of_bigDigit`.
-/

namespace DigitRelax

open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique

/-- Digit positions `i < k` at which the base-`p` digits of `a` and `b` sum to at least `p`. -/
def bigDigits (p k a b : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i => p ≤ a / p ^ i % p + b / p ^ i % p

lemma mod_pow_succ_eq (p a j : ℕ) :
    a % p ^ (j + 1) = a % p ^ j + p ^ j * (a / p ^ j % p) := Nat.mod_pow_succ

/-- A big digit sum at position `j` forces a carry at level `j + 1`. -/
lemma carry_of_bigDigit {p a b j : ℕ} (h : p ≤ a / p ^ j % p + b / p ^ j % p) :
    p ^ (j + 1) ≤ a % p ^ (j + 1) + b % p ^ (j + 1) := by
  rw [mod_pow_succ_eq, mod_pow_succ_eq, pow_succ]
  have : p ^ j * p ≤ p ^ j * (a / p ^ j % p + b / p ^ j % p) := Nat.mul_le_mul_left _ h
  rw [mul_add] at this
  generalize p ^ j * (a / p ^ j % p) = X at *
  generalize p ^ j * (b / p ^ j % p) = Y at *
  generalize a % p ^ j = U at *
  generalize b % p ^ j = V at *
  generalize p ^ j * p = W at *
  omega

/-- The lowest carry level `j + 1` sits on a big digit at position `j`. -/
lemma bigDigit_of_first_carry {p a b j : ℕ} (_hp : 2 ≤ p)
    (hlow : a % p ^ j + b % p ^ j < p ^ j)
    (hc : p ^ (j + 1) ≤ a % p ^ (j + 1) + b % p ^ (j + 1)) :
    p ≤ a / p ^ j % p + b / p ^ j % p := by
  rw [mod_pow_succ_eq, mod_pow_succ_eq, pow_succ] at hc
  by_contra hlt
  have h1 : a / p ^ j % p + b / p ^ j % p + 1 ≤ p := by omega
  have h2 : p ^ j * (a / p ^ j % p + b / p ^ j % p + 1) ≤ p ^ j * p :=
    Nat.mul_le_mul_left _ h1
  rw [mul_add, mul_add, mul_one] at h2
  generalize p ^ j * (a / p ^ j % p) = X at *
  generalize p ^ j * (b / p ^ j % p) = Y at *
  generalize a % p ^ j = U at *
  generalize b % p ^ j = V at *
  generalize p ^ j * p = W at *
  omega

/-- Exactly one carry implies exactly one big digit position. -/
theorem bigDigits_card_eq_one {p k a b : ℕ} (hp : 2 ≤ p)
    (hc : carryCount p (k + 1) a b = 1) : (bigDigits p k a b).card = 1 := by
  unfold carryCount at hc
  set C := (Finset.Ico 1 (k + 1)).filter fun i => p ^ i ≤ a % p ^ i + b % p ^ i with hC
  -- at most one: `j ↦ j + 1` injects big digits into carry levels
  have hle : (bigDigits p k a b).card ≤ C.card := by
    apply Finset.card_le_card_of_injOn (fun j => j + 1)
    · intro j hj
      simp only [bigDigits, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
      simp only [hC, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
      exact ⟨⟨by omega, by omega⟩, carry_of_bigDigit hj.2⟩
    · intro x _ y _ hxy
      simpa using hxy
  -- at least one: the lowest carry level
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hex : ∃ i, 1 ≤ i ∧ i ≤ k ∧ p ^ i ≤ a % p ^ i + b % p ^ i := by
    obtain ⟨i, hi⟩ := hne
    simp only [hC, Finset.mem_filter, Finset.mem_Ico] at hi
    exact ⟨i, hi.1.1, by omega, hi.2⟩
  classical
  let i0 := Nat.find hex
  have hi0 : 1 ≤ i0 ∧ i0 ≤ k ∧ p ^ i0 ≤ a % p ^ i0 + b % p ^ i0 := Nat.find_spec hex
  obtain ⟨j, hj⟩ : ∃ j, i0 = j + 1 := ⟨i0 - 1, by omega⟩
  have hlow : a % p ^ j + b % p ^ j < p ^ j := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [Nat.mod_one]
    · by_contra hge'
      have hge : p ^ j ≤ a % p ^ j + b % p ^ j := by omega
      have hmin := Nat.find_min hex (show j < i0 by omega)
      exact hmin ⟨hpos, by omega, hge⟩
  have hbig : j ∈ bigDigits p k a b := by
    simp only [bigDigits, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, bigDigit_of_first_carry hp hlow ?_⟩
    rw [← hj]; exact hi0.2.2
  have hpos : 0 < (bigDigits p k a b).card := Finset.card_pos.mpr ⟨j, hbig⟩
  omega

/-- Clique version: in an exact-one Pascal clique every distinct pair has exactly one big
digit position. -/
theorem clique_bigDigits_card_eq_one {p k : ℕ} {A : Finset ℕ} (hp : p.Prime)
    (hA : ExactOneCarryPascalClique.IsExactOnePascalClique p k A) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (bigDigits p k a b).card = 1 := fun a ha b hb hab =>
  bigDigits_card_eq_one hp.two_le (clique_carryCount_eq_one hp hA a ha b hb hab)

end DigitRelax
