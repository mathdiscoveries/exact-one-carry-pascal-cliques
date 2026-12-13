/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactOneCarryPascalClique.Defs
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M001
open _root_.ExactOneCarryPascalClique

/-!
# Carry-count reformulation (Kummer's theorem)

For a **prime** base `p` (`hp : p.Prime`) and a carry-level bound `B` covering all
relevant base-`p` carry positions (`hB : Nat.log p (a + b) < B`),
`ExactPrimePowerDvd p (choose (a+b) a)` is equivalent to having `carryCount p B a b = 1`,
where carries are counted over `i ∈ Finset.Ico 1 B` as in Mathlib's `factorization_choose'`.
Both hypotheses are essential: for composite bases `m` (such as `m = 9` with `a = 4, b = 6`),
having one base-`m` carry does not imply `m ∣ choose (a + b) a`, and truncating `B`
below `Nat.log p (a + b) + 1` omits higher carry levels.
-/

namespace ExactOneCarryPascalClique

/-- Number of carries when adding `a` and `b` in base `p`, counted at levels `1 ≤ i < B`. -/
def carryCount (p B a b : ℕ) : ℕ :=
  ((Finset.Ico 1 B).filter fun i => p ^ i ≤ a % p ^ i + b % p ^ i).card

lemma carryCount_comm (p B a b : ℕ) : carryCount p B a b = carryCount p B b a := by
  unfold carryCount
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [add_comm]

/-- Kummer's theorem for prime `p` (`hp : p.Prime`) and carry-level bound
`hB : Nat.log p (a + b) < B`: `p ‖ C(a + b, a)` iff `carryCount p B a b = 1`. -/
theorem exactPrimePowerDvd_choose_iff {p a b B : ℕ} (hp : p.Prime)
    (hB : Nat.log p (a + b) < B) :
    ExactPrimePowerDvd p ((a + b).choose a) ↔ carryCount p B a b = 1 := by
  have hne : (a + b).choose a ≠ 0 := (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have hfac : ((a + b).choose a).factorization p = carryCount p B a b := by
    have hB' : Nat.log p (b + a) < B := by rwa [add_comm]
    have := Nat.factorization_choose' (n := b) (k := a) hp hB'
    rw [add_comm b a] at this
    rw [this]
    rfl
  unfold ExactPrimePowerDvd
  have h1 : p ∣ (a + b).choose a ↔ 1 ≤ ((a + b).choose a).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hne, pow_one]
  rw [h1, hp.pow_dvd_iff_le_factorization hne, hfac]
  omega

lemma log_add_lt_of_lt_pow {p k a b : ℕ} (hp : 2 ≤ p) (ha : a < p ^ k) (hb : b < p ^ k) :
    Nat.log p (a + b) < k + 1 := by
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · rw [h0]; simp
  · apply Nat.log_lt_of_lt_pow hpos.ne'
    calc a + b < p ^ k + p ^ k := Nat.add_lt_add ha hb
      _ = 2 * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
      _ = p ^ (k + 1) := by rw [pow_succ']

/-- A clique in the sense of the target is a carry-count clique with exactly one carry. -/
theorem clique_carryCount_eq_one {p k : ℕ} {A : Finset ℕ} (hp : p.Prime)
    (hA : IsExactOnePascalClique p k A) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → carryCount p (k + 1) a b = 1 := by
  intro a ha b hb hab
  exact (exactPrimePowerDvd_choose_iff hp
    (log_add_lt_of_lt_pow hp.two_le (hA.1 a ha) (hA.1 b hb))).1 (hA.2 a ha b hb hab)

end ExactOneCarryPascalClique
