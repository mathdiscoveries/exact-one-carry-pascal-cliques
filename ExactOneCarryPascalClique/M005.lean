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
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M005
open _root_.ExactOneCarryPascalClique

/-!
# Carry-in-free box bound `zk_hiBox_card`

For an odd prime `p = 2h + 1` and `m ≥ 1`, the carry-in-free box
`hiBox p m = {q < p^m : carries(q + q + 1) = 0}`, with carries counted at levels `1, …, m`, has
at most `h (h + 1)^(m - 1)` elements.  Induction on `m`, peeling the top digit:
`q ↦ (q % p^m, q / p^m)` injects `hiBox p (m + 1)` into `hiBox p m ×ˢ range (h + 1)`.

The proof of the main theorem does not use this module. The count it needs, for an arbitrary
finite set of such numbers, is `M006.card_noCarryIn_le`.
-/

namespace HiBoxCard

open ExactOneCarryPascalClique.Mod.M004.CarryInShift (carryCountIn)

/-- Carry-in-free box: the `q < p ^ m` for which `q + q + 1` has no carry at levels
`1 ≤ i ≤ m`. -/
def hiBox (p m : ℕ) : Finset ℕ :=
  (Finset.range (p ^ m)).filter fun q => carryCountIn p (m + 1) q q = 0

theorem mem_hiBox {p m q : ℕ} : q ∈ hiBox p m ↔
    q < p ^ m ∧ ∀ i, 1 ≤ i → i < m + 1 → ¬ p ^ i ≤ q % p ^ i + q % p ^ i + 1 := by
  unfold hiBox carryCountIn
  rw [Finset.mem_filter, Finset.mem_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi1 hi2 => h2 ⟨hi1, hi2⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => h2 i hi.1 hi.2⟩

theorem zk_hiBox_card (p m : ℕ) (hp : p.Prime) (hodd : Odd p) (hm : 1 ≤ m) :
    (hiBox p m).card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1) := by
  have hph : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨t, ht⟩ := hodd; omega
  have hh1 : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
  have hp0 : 0 < p := hp.pos
  induction m, hm using Nat.le_induction with
  | base =>
      have hsub : hiBox p 1 ⊆ Finset.range ((p - 1) / 2) := by
        intro q hq
        rw [mem_hiBox] at hq
        have h1 := hq.2 1 le_rfl (by omega)
        rw [pow_one] at hq h1
        rw [Nat.mod_eq_of_lt hq.1] at h1
        rw [Finset.mem_range]; omega
      simpa using Finset.card_le_card hsub
  | succ m hm ih =>
      have hpm : 0 < p ^ m := pow_pos hp0 m
      have hinj : (hiBox p (m + 1)).card ≤
          (hiBox p m ×ˢ Finset.range ((p - 1) / 2 + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun q => (q % p ^ m, q / p ^ m))
        · intro q hq
          have hq' := mem_hiBox.1 (Finset.mem_coe.1 hq)
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
          refine ⟨mem_hiBox.2 ⟨Nat.mod_lt _ hpm, fun i hi1 hi2 => ?_⟩, ?_⟩
          · have hdvd : p ^ i ∣ p ^ m := Nat.pow_dvd_pow p (by omega)
            rw [Nat.mod_mod_of_dvd _ hdvd]
            exact hq'.2 i hi1 (by omega)
          · have htop := hq'.2 (m + 1) (by omega) (by omega)
            rw [Nat.mod_eq_of_lt hq'.1] at htop
            by_contra hc
            have hd : (p - 1) / 2 + 1 ≤ q / p ^ m := by omega
            have hq_ge : ((p - 1) / 2 + 1) * p ^ m ≤ q :=
              le_trans (Nat.mul_le_mul_right _ hd) (Nat.div_mul_le_self q (p ^ m))
            have hpow : p ^ (m + 1) = p * p ^ m := by rw [pow_succ']
            have h2 : p * p ^ m < 2 * (((p - 1) / 2 + 1) * p ^ m) + 1 := by
              have : 2 * ((p - 1) / 2 + 1) = p + 1 := by omega
              calc p * p ^ m < (p + 1) * p ^ m + 1 := by nlinarith
                _ = 2 * (((p - 1) / 2 + 1) * p ^ m) + 1 := by rw [← this]; ring
            omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          rw [← Nat.mod_add_div a (p ^ m), ← Nat.mod_add_div b (p ^ m), hab.1, hab.2]
      rw [Finset.card_product, Finset.card_range] at hinj
      calc (hiBox p (m + 1)).card
          ≤ (hiBox p m).card * ((p - 1) / 2 + 1) := hinj
        _ ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1) * ((p - 1) / 2 + 1) :=
            Nat.mul_le_mul_right _ ih
        _ = ((p - 1) / 2) * ((p + 1) / 2) ^ (m + 1 - 1) := by
            rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, hh1]; ring

end HiBoxCard
