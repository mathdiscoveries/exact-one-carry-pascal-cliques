/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactOneCarryPascalClique.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import ExactOneCarryPascalClique.M001
import ExactOneCarryPascalClique.M002
import ExactOneCarryPascalClique.M003
import ExactOneCarryPascalClique.M004
import ExactOneCarryPascalClique.M005
import ExactOneCarryPascalClique.M006
import ExactOneCarryPascalClique.M007
import ExactOneCarryPascalClique.M008
import ExactOneCarryPascalClique.M009
import ExactOneCarryPascalClique.M010
import ExactOneCarryPascalClique.M011

/-!
# Pure-Kernel Proofs for `ExactOneCarryPascalClique`

Proves all 5 compared theorems declared in `Challenge.lean` (`exact_one_carry_pascal_clique_bound`,
`sharpness_top_digit_family`, `obstruction_non_top_carry_p3_k3`,
`necessity_even_prime_p2_exceeds_formula`, `necessity_composite_m9_breaks_top_digit_family`).
Zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ExactOneCarryPascalClique

/-- `lowDigitsSet p h m` consists of all natural numbers `< p^m` whose base-`p` digits all lie
in `{0, 1, …, h}`. -/
private def lowDigitsSet (p h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 =>
      (lowDigitsSet p h m).biUnion fun r =>
        (Finset.range (h + 1)).image fun d => d * p ^ m + r

private lemma zero_mem_lowDigitsSet (p h : ℕ) : ∀ m : ℕ, 0 ∈ lowDigitsSet p h m
  | 0 => by simp [lowDigitsSet]
  | m + 1 => by
      simp only [lowDigitsSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      exact ⟨0, zero_mem_lowDigitsSet p h m, 0, Nat.zero_lt_succ h, by simp⟩

private lemma lowDigitsSet_lt {p h : ℕ} (hp : 2 * h + 1 = p) :
    ∀ (m : ℕ), ∀ x ∈ lowDigitsSet p h m, x < p ^ m
  | 0, x, hx => by
      simp only [lowDigitsSet, Finset.mem_singleton] at hx
      subst hx
      simp
  | m + 1, x, hx => by
      simp only [lowDigitsSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with ⟨r, hr, d, hd, rfl⟩
      have hr_lt : r < p ^ m := lowDigitsSet_lt hp m r hr
      have hd_lt : d + 1 ≤ p := by omega
      have hmul : (d + 1) * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right (p ^ m) hd_lt
      calc d * p ^ m + r
          < d * p ^ m + p ^ m := Nat.add_lt_add_left hr_lt _
        _ = (d + 1) * p ^ m := by ring
        _ ≤ p * p ^ m := hmul
        _ = p ^ (m + 1) := by rw [pow_succ']

private lemma lowDigitsSet_mod_add_lt {p h : ℕ} (hp : 2 * h + 1 = p) :
    ∀ (m : ℕ), ∀ x ∈ lowDigitsSet p h m, ∀ y ∈ lowDigitsSet p h m,
      ∀ i : ℕ, 1 ≤ i → i ≤ m → x % p ^ i + y % p ^ i < p ^ i
  | 0, _, _, _, _, i, hi1, him => by omega
  | m + 1, x, hx, y, hy, i, hi1, him => by
      simp only [lowDigitsSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hx hy
      rcases hx with ⟨r₁, hr₁, d₁, hd₁, rfl⟩
      rcases hy with ⟨r₂, hr₂, d₂, hd₂, rfl⟩
      by_cases hle : i ≤ m
      · have hdvd : p ^ i ∣ p ^ m := Nat.pow_dvd_pow p hle
        rcases hdvd with ⟨q, hq⟩
        have h1 : (d₁ * p ^ m + r₁) % p ^ i = r₁ % p ^ i := by
          rw [hq, ← mul_assoc, mul_comm d₁ (p ^ i), mul_assoc, Nat.mul_add_mod]
        have h2 : (d₂ * p ^ m + r₂) % p ^ i = r₂ % p ^ i := by
          rw [hq, ← mul_assoc, mul_comm d₂ (p ^ i), mul_assoc, Nat.mul_add_mod]
        rw [h1, h2]
        exact lowDigitsSet_mod_add_lt hp m r₁ hr₁ r₂ hr₂ i hi1 hle
      · have hi_eq : i = m + 1 := by omega
        subst hi_eq
        have hx_lt : d₁ * p ^ m + r₁ < p ^ (m + 1) := by
          refine lowDigitsSet_lt hp (m + 1) _ ?_
          simp only [lowDigitsSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
          exact ⟨r₁, hr₁, d₁, hd₁, rfl⟩
        have hy_lt : d₂ * p ^ m + r₂ < p ^ (m + 1) := by
          refine lowDigitsSet_lt hp (m + 1) _ ?_
          simp only [lowDigitsSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
          exact ⟨r₂, hr₂, d₂, hd₂, rfl⟩
        rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt]
        have hr_sum : r₁ + r₂ < p ^ m := by
          cases m with
          | zero =>
              simp only [lowDigitsSet, Finset.mem_singleton] at hr₁ hr₂
              subst hr₁; subst hr₂; simp
          | succ m' =>
              have hr₁_lt := lowDigitsSet_lt hp (m' + 1) r₁ hr₁
              have hr₂_lt := lowDigitsSet_lt hp (m' + 1) r₂ hr₂
              have hprev := lowDigitsSet_mod_add_lt hp (m' + 1) r₁ hr₁ r₂ hr₂ (m' + 1)
                (Nat.succ_le_succ (Nat.zero_le _)) le_rfl
              rwa [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hprev
        have hd_sum : d₁ + d₂ + 1 ≤ p := by omega
        have hmul : (d₁ + d₂ + 1) * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right (p ^ m) hd_sum
        calc (d₁ * p ^ m + r₁) + (d₂ * p ^ m + r₂)
            = (d₁ + d₂) * p ^ m + (r₁ + r₂) := by ring
          _ < (d₁ + d₂) * p ^ m + p ^ m := Nat.add_lt_add_left hr_sum _
          _ = (d₁ + d₂ + 1) * p ^ m := by ring
          _ ≤ p * p ^ m := hmul
          _ = p ^ (m + 1) := by rw [pow_succ']

private lemma card_lowDigitsSet {p h : ℕ} (hp : 2 * h + 1 = p) :
    ∀ m : ℕ, (lowDigitsSet p h m).card = (h + 1) ^ m
  | 0 => by simp [lowDigitsSet]
  | m + 1 => by
      have hp_pos : 0 < p := by omega
      have hpm_pos : 0 < p ^ m := pow_pos hp_pos m
      simp only [lowDigitsSet]
      rw [Finset.card_biUnion]
      · have hterm : ∀ r ∈ lowDigitsSet p h m,
            ((Finset.range (h + 1)).image fun d => d * p ^ m + r).card = h + 1 := by
          intro r _
          rw [Finset.card_image_of_injective]
          · exact Finset.card_range (h + 1)
          · intro d₁ d₂ heq
            have hmul : d₁ * p ^ m = d₂ * p ^ m := Nat.add_right_cancel heq
            exact Nat.eq_of_mul_eq_mul_right hpm_pos hmul
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_lowDigitsSet hp m,
          pow_succ]
      · intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_image, Finset.mem_range] at hx₁ hx₂
        rcases hx₁ with ⟨d₁, _, rfl⟩
        rcases hx₂ with ⟨d₂, _, heq⟩
        have hr₁_lt := lowDigitsSet_lt hp m r₁ hr₁
        have hr₂_lt := lowDigitsSet_lt hp m r₂ hr₂
        have hmod : (d₁ * p ^ m + r₁) % p ^ m = (d₂ * p ^ m + r₂) % p ^ m := by
          rw [heq]
        rw [Nat.mul_add_mod', Nat.mul_add_mod', Nat.mod_eq_of_lt hr₁_lt,
          Nat.mod_eq_of_lt hr₂_lt] at hmod
        exact hne hmod

private lemma exactPrimePowerDvd_of_top_carry {p h m d₁ d₂ r₁ r₂ : ℕ}
    (hp : p.Prime) (hph : 2 * h + 1 = p) (hd₁_lt : d₁ < p) (hd₂_lt : d₂ < p)
    (hsum : p ≤ d₁ + d₂) (hr₁ : r₁ ∈ lowDigitsSet p h m) (hr₂ : r₂ ∈ lowDigitsSet p h m) :
    ExactPrimePowerDvd p (Nat.choose ((d₁ * p ^ m + r₁) + (d₂ * p ^ m + r₂)) (d₁ * p ^ m + r₁)) := by
  let a := d₁ * p ^ m + r₁
  let b := d₂ * p ^ m + r₂
  have hp_pos : 0 < p := hp.pos
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hr₁_lt : r₁ < p ^ m := lowDigitsSet_lt hph m r₁ hr₁
  have hr₂_lt : r₂ < p ^ m := lowDigitsSet_lt hph m r₂ hr₂
  have ha_lt : a < p ^ (m + 1) := by
    have hmul : (d₁ + 1) * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right (p ^ m) hd₁_lt
    calc a < d₁ * p ^ m + p ^ m := Nat.add_lt_add_left hr₁_lt _
      _ = (d₁ + 1) * p ^ m := by ring
      _ ≤ p * p ^ m := hmul
      _ = p ^ (m + 1) := by rw [pow_succ']
  have hb_lt : b < p ^ (m + 1) := by
    have hmul : (d₂ + 1) * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right (p ^ m) hd₂_lt
    calc b < d₂ * p ^ m + p ^ m := Nat.add_lt_add_left hr₂_lt _
      _ = (d₂ + 1) * p ^ m := by ring
      _ ≤ p * p ^ m := hmul
      _ = p ^ (m + 1) := by rw [pow_succ']
  have hab_lt : a + b < p ^ (m + 2) := by
    have h2 : 2 * p ^ (m + 1) < p * p ^ (m + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp_pos (m + 1))
    calc a + b < p ^ (m + 1) + p ^ (m + 1) := Nat.add_lt_add ha_lt hb_lt
      _ = 2 * p ^ (m + 1) := by ring
      _ < p * p ^ (m + 1) := h2
      _ = p ^ (m + 2) := by rw [← pow_succ']
  have hab_ge : p ^ (m + 1) ≤ a + b := by
    have hmul : p * p ^ m ≤ (d₁ + d₂) * p ^ m := Nat.mul_le_mul_right (p ^ m) hsum
    calc p ^ (m + 1) = p * p ^ m := by rw [pow_succ']
      _ ≤ (d₁ + d₂) * p ^ m := hmul
      _ ≤ (d₁ + d₂) * p ^ m + (r₁ + r₂) := Nat.le_add_right _ _
      _ = a + b := by dsimp only [a, b]; ring
  have hab_ne : a + b ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (pow_pos hp_pos (m + 1)) hab_ge)
  have hlog : Nat.log p (a + b) < m + 2 := Nat.log_lt_of_lt_pow hab_ne hab_lt
  have hfilt : (Finset.Ico 1 (m + 2)).filter (fun i => p ^ i ≤ a % p ^ i + b % p ^ i) = {m + 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi1, him2⟩, hge⟩
      by_contra hne
      have hle : i ≤ m := by omega
      have hdvd : p ^ i ∣ p ^ m := Nat.pow_dvd_pow p hle
      rcases hdvd with ⟨q, hq⟩
      have h1 : a % p ^ i = r₁ % p ^ i := by
        dsimp only [a]
        rw [hq, ← mul_assoc, mul_comm d₁ (p ^ i), mul_assoc, Nat.mul_add_mod]
      have h2 : b % p ^ i = r₂ % p ^ i := by
        dsimp only [b]
        rw [hq, ← mul_assoc, mul_comm d₂ (p ^ i), mul_assoc, Nat.mul_add_mod]
      rw [h1, h2] at hge
      have hlt := lowDigitsSet_mod_add_lt hph m r₁ hr₁ r₂ hr₂ i hi1 hle
      omega
    · rintro rfl
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
      exact hab_ge
  have hem : emultiplicity p (Nat.choose (a + b) a) = (1 : ℕ) := by
    have hcomm : Nat.choose (a + b) a = Nat.choose (b + a) a := by rw [add_comm]
    rw [hcomm, Nat.Prime.emultiplicity_choose' hp (add_comm a b ▸ hlog)]
    have hcomm_f :
        (Finset.Ico 1 (m + 2)).filter (fun i => p ^ i ≤ a % p ^ i + b % p ^ i) = {m + 1} := hfilt
    rw [hcomm_f]
    simp
  refine ⟨?_, ?_⟩
  · have h1 : p ^ 1 ∣ Nat.choose (a + b) a := by
      rw [pow_dvd_iff_le_emultiplicity, hem]
    simpa using h1
  · intro h2
    rw [pow_dvd_iff_le_emultiplicity, hem] at h2
    have hle : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
    omega

/-- Universal exact attainment: for every odd prime `p` and `k ≥ 1`, there exists an exact-1 Pascal
clique `A ⊆ [0, p^k)` of exact cardinality `((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1`.
The proof constructs this attaining clique using the top-digit carry family `A*(p, k)`. -/
theorem sharpness_top_digit_family (p k : ℕ) (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    ∃ A : Finset ℕ,
      A.card = ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1 ∧ IsExactOnePascalClique p k A := by
  let h := (p - 1) / 2
  have hph : 2 * h + 1 = p := by
    rcases hodd with ⟨t, ht⟩
    dsimp only [h]
    omega
  have hh1 : h + 1 = (p + 1) / 2 := by omega
  have hp_pos : 0 < p := hp.pos
  have hpm_pos : 0 < p ^ (k - 1) := pow_pos hp_pos (k - 1)
  let m := k - 1
  let hiPart : Finset ℕ :=
    (Finset.Icc (h + 1) (p - 1)).biUnion fun d =>
      (lowDigitsSet p h m).image fun r => d * p ^ m + r
  let anchor : ℕ := h * p ^ m
  have hanchor_not_mem : anchor ∉ hiPart := by
    intro hmem
    simp only [hiPart, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hmem
    rcases hmem with ⟨d, ⟨hd_lo, _⟩, r, hr, heq⟩
    have hr_lt : r < p ^ m := lowDigitsSet_lt hph m r hr
    have hdiv : (d * p ^ m + r) / p ^ m = anchor / p ^ m := by rw [heq]
    have hlhs : (d * p ^ m + r) / p ^ m = d := by
      rw [mul_comm, Nat.mul_add_div hpm_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    have hrhs : anchor / p ^ m = h := Nat.mul_div_cancel h hpm_pos
    rw [hlhs, hrhs] at hdiv
    omega
  have hhi_card : hiPart.card = h * (h + 1) ^ m := by
    dsimp only [hiPart]
    rw [Finset.card_biUnion]
    · have hterm : ∀ d ∈ Finset.Icc (h + 1) (p - 1),
          ((lowDigitsSet p h m).image fun r => d * p ^ m + r).card = (h + 1) ^ m := by
        intro d _
        rw [Finset.card_image_of_injective]
        · exact card_lowDigitsSet hph m
        · intro r₁ r₂ heq
          exact Nat.add_left_cancel heq
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
      have hcnt : p - 1 + 1 - (h + 1) = h := by omega
      rw [hcnt]
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨r₁, hr₁, rfl⟩
      rcases hx₂ with ⟨r₂, hr₂, heq⟩
      have hr₁_lt : r₁ < p ^ m := lowDigitsSet_lt hph m r₁ hr₁
      have hr₂_lt : r₂ < p ^ m := lowDigitsSet_lt hph m r₂ hr₂
      have hdiv : (d₁ * p ^ m + r₁) / p ^ m = (d₂ * p ^ m + r₂) / p ^ m := by rw [heq]
      have hlhs : (d₁ * p ^ m + r₁) / p ^ m = d₁ := by
        rw [mul_comm, Nat.mul_add_div hpm_pos, Nat.div_eq_of_lt hr₁_lt, add_zero]
      have hrhs : (d₂ * p ^ m + r₂) / p ^ m = d₂ := by
        rw [mul_comm, Nat.mul_add_div hpm_pos, Nat.div_eq_of_lt hr₂_lt, add_zero]
      rw [hlhs, hrhs] at hdiv
      exact hne hdiv
  let A : Finset ℕ := insert anchor hiPart
  have hcard : A.card = ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1 := by
    rw [Finset.card_insert_of_notMem hanchor_not_mem, hhi_card, ← hh1]
  refine ⟨A, hcard, ?_, ?_⟩
  · intro a ha
    have hkm : m + 1 = k := by omega
    rw [← hkm]
    rcases Finset.mem_insert.mp ha with rfl | hhi
    · calc anchor = h * p ^ m := rfl
        _ < p * p ^ m := Nat.mul_lt_mul_of_pos_right (by omega) hpm_pos
        _ = p ^ (m + 1) := by rw [pow_succ']
    · simp only [hiPart, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hhi
      rcases hhi with ⟨d, ⟨_, hd_hi⟩, r, hr, rfl⟩
      have hr_lt : r < p ^ m := lowDigitsSet_lt hph m r hr
      have hd_le : d + 1 ≤ p := by omega
      calc d * p ^ m + r < d * p ^ m + p ^ m := Nat.add_lt_add_left hr_lt _
        _ = (d + 1) * p ^ m := by ring
        _ ≤ p * p ^ m := Nat.mul_le_mul_right (p ^ m) hd_le
        _ = p ^ (m + 1) := by rw [pow_succ']
  · intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha_hi <;>
      rcases Finset.mem_insert.mp hb with rfl | hb_hi
    · exact absurd rfl hne
    · simp only [hiPart, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hb_hi
      rcases hb_hi with ⟨d₂, ⟨hd₂_lo, hd₂_hi⟩, r₂, hr₂, rfl⟩
      have ha0 : anchor = h * p ^ m + 0 := by simp [anchor]
      rw [ha0]
      exact exactPrimePowerDvd_of_top_carry hp hph (by omega) (by omega) (by omega)
        (zero_mem_lowDigitsSet p h m) hr₂
    · simp only [hiPart, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at ha_hi
      rcases ha_hi with ⟨d₁, ⟨hd₁_lo, hd₁_hi⟩, r₁, hr₁, rfl⟩
      have hb0 : anchor = h * p ^ m + 0 := by simp [anchor]
      rw [hb0]
      exact exactPrimePowerDvd_of_top_carry hp hph (by omega) (by omega) (by omega)
        hr₁ (zero_mem_lowDigitsSet p h m)
    · simp only [hiPart, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at ha_hi hb_hi
      rcases ha_hi with ⟨d₁, ⟨hd₁_lo, hd₁_hi⟩, r₁, hr₁, rfl⟩
      rcases hb_hi with ⟨d₂, ⟨hd₂_lo, hd₂_hi⟩, r₂, hr₂, rfl⟩
      exact exactPrimePowerDvd_of_top_carry hp hph (by omega) (by omega) (by omega) hr₁ hr₂

/-- Structural obstruction (`0 sorry`): at `(p, k) = (3, 3)`, the 5-element clique
`{10, 11, 14, 18, 21}` (`101_3, 102_3, 112_3, 200_3, 210_3`) achieves the maximum `5` while
containing three elements `< 2 * 3^2 = 18` whose mutual additions carry at digit `0` rather than
the top digit `2`. The statement gives the size, the clique property and the count below `18`.
That `5` is the maximum is `exact_one_carry_pascal_clique_bound`, and the carry positions are a
check by hand. -/
theorem obstruction_non_top_carry_p3_k3 :
    ({10, 11, 14, 18, 21} : Finset ℕ).card = 5 ∧
      IsExactOnePascalClique 3 3 {10, 11, 14, 18, 21} ∧
      (({10, 11, 14, 18, 21} : Finset ℕ).filter (fun x => x < 18)).card = 3 := by
  refine ⟨by decide, ⟨by decide, ?_⟩, by decide⟩
  intro a ha b hb hne
  fin_cases ha <;> fin_cases hb <;> simp_all [ExactPrimePowerDvd] <;> decide

/-- Necessity of oddness (`0 sorry`): for the even prime `p = 2` and `k = 3`, `{4, 5, 6}` is an
exact-1 Pascal clique of cardinality `3`, exceeding `((2 - 1) / 2) * ((2 + 1) / 2) ^ 2 + 1 = 1`. -/
theorem necessity_even_prime_p2_exceeds_formula :
    IsExactOnePascalClique 2 3 {4, 5, 6} ∧
      ((2 - 1) / 2) * ((2 + 1) / 2) ^ (3 - 1) + 1 < ({4, 5, 6} : Finset ℕ).card := by
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  intro a ha b hb hne
  fin_cases ha <;> fin_cases hb <;> simp_all [ExactPrimePowerDvd] <;> decide

/-- Failure of the displayed top-digit construction at composite modulus `m = 9`, `k = 1`:
`{4, 5, 6, 7, 8}` fails `IsExactOnePascalClique 9 1` (specifically `9 ∤ C(10, 4) = 210`). -/
theorem necessity_composite_m9_breaks_top_digit_family :
    ¬ IsExactOnePascalClique 9 1 {4, 5, 6, 7, 8} := by
  intro h
  have h46 := h.2 4 (by decide) 6 (by decide) (by decide)
  exact absurd h46.1 (by decide)



open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique
  (carryCount clique_carryCount_eq_one exactPrimePowerDvd_choose_iff log_add_lt_of_lt_pow)

/-- In a one-digit exact-one clique, distinct elements sum to at least `p`. -/
private lemma zk_base_pair_sum {p : ℕ} (hp : p.Prime) {A : Finset ℕ}
    (hA : IsExactOnePascalClique p 1 A) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → p ≤ a + b :=
  ExactOneCarryPascalClique.Mod.M011.ExactOneCarryPascalClique.CloseHelper.zk_base_pair_sum' hp hA

/-- **Base case `k = 1` (0 sorry).**
-- Proof idea: digits `≤ h` pairwise sum to `< p`, so at most one of them; the rest lie in
-- `(h, p)`, which has `h` elements. -/
private lemma zk_base_k_one (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : Finset ℕ)
    (hA : IsExactOnePascalClique p 1 A) : A.card ≤ (p - 1) / 2 + 1 :=
  ExactOneCarryPascalClique.Mod.M011.ExactOneCarryPascalClique.CloseHelper.zk_base_k_one' p hp hodd A hA

-- Digit-shift lemmas, with the same statements as in `M003.DigitShift` (0 sorry).
private lemma zk_mod_pow_succ_shift {p : ℕ} (hp : 0 < p) (t u i : ℕ) (hu : u < p) :
    (p * t + u) % p ^ (i + 1) = p * (t % p ^ i) + u := by
  have hq : 0 < p ^ i := pow_pos hp i
  have hlt : p * (t % p ^ i) + u < p * p ^ i := by
    have h1 : t % p ^ i + 1 ≤ p ^ i := Nat.mod_lt _ hq
    have h2 : p * (t % p ^ i + 1) ≤ p * p ^ i := Nat.mul_le_mul_left _ h1
    rw [mul_add, mul_one] at h2
    omega
  have hdecomp : p * t + u = (p * (t % p ^ i) + u) + (p * p ^ i) * (t / p ^ i) := by
    conv_lhs => rw [← Nat.mod_add_div t (p ^ i)]
    ring
  rw [hdecomp, pow_succ', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma zk_level_shift {p x y u u' Q : ℕ} (hu : u + u' < p) :
    p * Q ≤ (p * x + u) + (p * y + u') ↔ Q ≤ x + y := by
  constructor
  · intro h
    by_contra hlt
    have h1 : x + y + 1 ≤ Q := by omega
    have h2 : p * (x + y + 1) ≤ p * Q := Nat.mul_le_mul_left _ h1
    rw [mul_add, mul_add, mul_one] at h2
    omega
  · intro h
    have h2 : p * Q ≤ p * (x + y) := Nat.mul_le_mul_left _ h
    rw [mul_add] at h2
    omega

/-- Carry counts shift by one digit when the last digits do not carry. -/
private theorem zk_carryCount_shift {p : ℕ} (hp : 0 < p) (k t t' u u' : ℕ) (hu : u + u' < p) :
    carryCount p (k + 2) (p * t + u) (p * t' + u') = carryCount p (k + 1) t t' := by
  have hu1 : u < p := by omega
  have hu2 : u' < p := by omega
  unfold carryCount
  symm
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [zk_mod_pow_succ_shift hp t u i hu1, zk_mod_pow_succ_shift hp t' u' i hu2, pow_succ']
    exact (zk_level_shift hu).2 hi.2
  · intro a _ b _ h
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [zk_mod_pow_succ_shift hp t u i hu1, zk_mod_pow_succ_shift hp t' u' i hu2, pow_succ'] at hj
    have hlev := (zk_level_shift hu).1 hj.2
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, by omega⟩, hlev⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp only [pow_zero, Nat.mod_one] at hlev
      omega
    · exact h0

/-- One-digit carry: for one-digit `a, b`, exactly one carry forces `a + b ≥ p`
(`M011.zk_carry_one_digit'`). -/
private lemma zk_carry_one_digit {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h1 : carryCount p (1 + 1) a b = 1) : p ≤ a + b :=
  ExactOneCarryPascalClique.Mod.M011.ExactOneCarryPascalClique.CloseHelper.zk_carry_one_digit' ha hb h1

/-- Self-compatible bound, base `m = 1` (0 sorry): a one-digit `t` with `carries(t, t) = 1`
satisfies `2t ≥ p`, i.e. `t ∈ (h, p)`, which has `h` elements. -/
private lemma zk_self_compatible_one (p : ℕ) (hodd : Odd p) (T : Finset ℕ)
    (hT : IsExactOnePascalClique p 1 T)
    (hself : ∀ t ∈ T, carryCount p (1 + 1) t t = 1) :
    T.card ≤ (p - 1) / 2 :=
  ExactOneCarryPascalClique.Mod.M011.ExactOneCarryPascalClique.CloseHelper.zk_self_compatible_one' p hodd T hT hself

/-- Self-compatible bound, inductive step `m → m + 1` when some element of `T` has last digit
`> (p - 1) / 2`. It calls the theorem of the same name in `M007.lean`, which applies the full
bound `M006.self_compatible_clique_bound` at length `m + 1`; the inductive hypothesis `ih` and
`hH` are not used. The split of `T` by last digit, the carry shifts and the cross-fiber count
are in `M006.lean`. -/
private lemma zk_self_compatible_step_high (p m : ℕ) (hp : p.Prime) (hodd : Odd p) (hm : 1 ≤ m)
    (ih : ∀ T : Finset ℕ, IsExactOnePascalClique p m T →
      (∀ t ∈ T, carryCount p (m + 1) t t = 1) →
      T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1))
    (T : Finset ℕ) (hT : IsExactOnePascalClique p (m + 1) T)
    (hself : ∀ t ∈ T, carryCount p (m + 1 + 1) t t = 1)
    (hH : ∃ t ∈ T, (p - 1) / 2 < t % p) :
    T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m + 1 - 1) :=
  ExactOneCarryPascalClique.Mod.M007.SelfCompatLeaf.zk_self_compatible_step_high
    p m hp hodd hm ih T hT hself hH

/-- Self-compatible step, low-last-digit case (0 sorry): truncations are again a
self-compatible clique and fibers inject into `range (h + 1)`. -/
private lemma zk_self_compatible_step_low (p m : ℕ) (hp : p.Prime) (hodd : Odd p)
    (ih : ∀ T : Finset ℕ, IsExactOnePascalClique p m T →
      (∀ t ∈ T, carryCount p (m + 1) t t = 1) →
      T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1))
    (T : Finset ℕ) (hT : IsExactOnePascalClique p (m + 1) T)
    (hself : ∀ t ∈ T, carryCount p (m + 1 + 1) t t = 1)
    (hL : ∀ t ∈ T, t % p ≤ (p - 1) / 2) (hm : 1 ≤ m) :
    T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m + 1 - 1) := by
  have hp0 : 0 < p := hp.pos
  have hph : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨t, ht⟩ := hodd; omega
  have hh1 : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
  rw [hh1] at ih ⊢
  set h := (p - 1) / 2 with hh
  have hF1 : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → carryCount p (m + 1) (a / p) (b / p) = 1 := by
    intro a ha b hb hab
    have h1 := clique_carryCount_eq_one hp hT a ha b hb hab
    have hs := zk_carryCount_shift hp0 m (a / p) (b / p) (a % p) (b % p)
      (by have := hL a ha; have := hL b hb; omega)
    rw [Nat.div_add_mod, Nat.div_add_mod] at hs
    rw [← hs]
    exact h1
  have hF0 : ∀ a ∈ T, carryCount p (m + 1) (a / p) (a / p) = 1 := by
    intro a ha
    have hs := zk_carryCount_shift hp0 m (a / p) (a / p) (a % p) (a % p)
      (by have := hL a ha; omega)
    rw [Nat.div_add_mod] at hs
    rw [← hs]
    exact hself a ha
  set U := T.image (· / p) with hU
  have hUlt : ∀ s ∈ U, s < p ^ m := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
    have := hT.1 a ha
    rw [pow_succ'] at this
    exact Nat.div_lt_of_lt_mul this
  have hUcl : IsExactOnePascalClique p m U := by
    refine ⟨hUlt, ?_⟩
    intro s hs s' hs' hne
    have hlog := log_add_lt_of_lt_pow hp.two_le (hUlt _ hs) (hUlt _ hs')
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs'
    have hab : a ≠ b := fun hab => hne (by rw [hab])
    exact (exactPrimePowerDvd_choose_iff hp hlog).2 (hF1 a ha b hb hab)
  have hUs : U.card ≤ h * (h + 1) ^ (m - 1) := by
    refine ih U hUcl ?_
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
    exact hF0 a ha
  have hTU : T.card ≤ U.card * (h + 1) := by
    calc T.card ≤ (U ×ˢ Finset.range (h + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun a => (a / p, a % p))
          · intro a ha
            have ha' : a ∈ T := by simpa using ha
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
            exact ⟨Finset.mem_image_of_mem _ ha', by have := hL a ha'; omega⟩
          · intro a _ b _ hab
            simp only [Prod.mk.injEq] at hab
            calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
              _ = p * (b / p) + b % p := by rw [hab.1, hab.2]
              _ = b := Nat.div_add_mod b p
      _ = U.card * (h + 1) := by rw [Finset.card_product, Finset.card_range]
  have hpow : (h + 1) ^ (m + 1 - 1) = (h + 1) * (h + 1) ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow]
  have := Nat.mul_le_mul_right (h + 1) hUs
  nlinarith [hTU, this]

private lemma zk_self_compatible_step (p m : ℕ) (hp : p.Prime) (hodd : Odd p) (hm : 1 ≤ m)
    (ih : ∀ T : Finset ℕ, IsExactOnePascalClique p m T →
      (∀ t ∈ T, carryCount p (m + 1) t t = 1) →
      T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1))
    (T : Finset ℕ) (hT : IsExactOnePascalClique p (m + 1) T)
    (hself : ∀ t ∈ T, carryCount p (m + 1 + 1) t t = 1) :
    T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m + 1 - 1) := by
  by_cases hH : ∃ t ∈ T, (p - 1) / 2 < t % p
  · exact zk_self_compatible_step_high p m hp hodd hm ih T hT hself hH
  · push Not at hH
    exact zk_self_compatible_step_low p m hp hodd ih T hT hself hH hm

-- Self-compatible clique bound. Induction on `m`: the base is `zk_self_compatible_one`, and the
-- step splits on whether some element has last digit `> (p - 1) / 2`.
private lemma zk_self_compatible_clique_bound (p m : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hm : 1 ≤ m) (T : Finset ℕ) (hT : IsExactOnePascalClique p m T)
    (hself : ∀ t ∈ T, carryCount p (m + 1) t t = 1) :
    T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1) := by
  induction m, hm using Nat.le_induction generalizing T with
  | base => simpa using zk_self_compatible_one p hodd T hT hself
  | succ m hm ih => exact zk_self_compatible_step p m hp hodd hm ih T hT hself

/-- Inductive step, low-last-digit case.
-- Proof idea: map `a ↦ a / p`; same-fiber pairs have low digits summing `≤ 2h < p`, so the
-- carry comes from `t + t`, making `t` self-compatible; fibers have size `≤ h + 1`.
-- Count, with `M = h (h + 1)^(k - 1)`: `|A| ≤ (h + 1) · #selfcompat + #other`, where
-- `#selfcompat ≤ M` and `#selfcompat + #other ≤ M + 1`, so `|A| ≤ (h + 1) M + 1`.
-- The bound at `k` (`ih`) and the self-compatible bound at `k` (`hsc`) are hypotheses. -/
private lemma zk_step_low (p k : ℕ) (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k)
    (ih : ∀ B : Finset ℕ, IsExactOnePascalClique p k B →
      B.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1)
    (hsc : ∀ T : Finset ℕ, IsExactOnePascalClique p k T →
      (∀ t ∈ T, carryCount p (k + 1) t t = 1) →
      T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1))
    (A : Finset ℕ) (hA : IsExactOnePascalClique p (k + 1) A)
    (hL : ∀ a ∈ A, a % p ≤ (p - 1) / 2) :
    A.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k + 1 - 1) + 1 := by
  have hp0 : 0 < p := hp.pos
  have hph : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨t, ht⟩ := hodd; omega
  have hh1 : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
  rw [hh1] at ih hsc ⊢
  set h := (p - 1) / 2 with hh
  -- carries of distinct clique elements are the carries of their truncations
  have hF1 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → carryCount p (k + 1) (a / p) (b / p) = 1 := by
    intro a ha b hb hab
    have h1 := clique_carryCount_eq_one hp hA a ha b hb hab
    have hs := zk_carryCount_shift hp0 k (a / p) (b / p) (a % p) (b % p)
      (by have := hL a ha; have := hL b hb; omega)
    rw [Nat.div_add_mod, Nat.div_add_mod] at hs
    rw [← hs]
    exact h1
  set T := A.image (· / p) with hT
  have hTlt : ∀ t ∈ T, t < p ^ k := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    have := hA.1 a ha
    rw [pow_succ'] at this
    exact Nat.div_lt_of_lt_mul this
  have hcl : ∀ U ⊆ T, IsExactOnePascalClique p k U := by
    intro U hU
    refine ⟨fun t ht => hTlt t (hU ht), ?_⟩
    intro t ht t' ht' hne
    have hlog := log_add_lt_of_lt_pow hp.two_le (hTlt _ (hU ht)) (hTlt _ (hU ht'))
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hU ht)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hU ht')
    have hab : a ≠ b := fun hab => hne (by rw [hab])
    exact (exactPrimePowerDvd_choose_iff hp hlog).2 (hF1 a ha b hb hab)
  set S := T.filter (fun t => carryCount p (k + 1) t t = 1) with hSdef
  have hS : S.card ≤ h * (h + 1) ^ (k - 1) :=
    hsc S (hcl S (Finset.filter_subset _ _)) (fun t ht => (Finset.mem_filter.1 ht).2)
  have hTcard : T.card ≤ h * (h + 1) ^ (k - 1) + 1 := ih T (hcl T (subset_refl _))
  -- elements over self-compatible truncations: inject `a ↦ (a / p, a % p)`
  have hA1 : (A.filter (fun a => a / p ∈ S)).card ≤ S.card * (h + 1) := by
    calc (A.filter (fun a => a / p ∈ S)).card ≤ (S ×ˢ Finset.range (h + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun a => (a / p, a % p))
          · intro a ha
            simp only [Finset.mem_coe, Finset.coe_filter, Finset.mem_filter,
              Set.mem_setOf_eq] at ha
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
            exact ⟨ha.2, by have := hL a ha.1; omega⟩
          · intro a _ b _ hab
            simp only [Prod.mk.injEq] at hab
            calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
              _ = p * (b / p) + b % p := by rw [hab.1, hab.2]
              _ = b := Nat.div_add_mod b p
      _ = S.card * (h + 1) := by rw [Finset.card_product, Finset.card_range]
  -- elements over non-self-compatible truncations: fibers are singletons
  have hA2 : (A.filter (fun a => a / p ∉ S)).card ≤ (T.filter (fun t => t ∉ S)).card := by
    apply Finset.card_le_card_of_injOn (fun a => a / p)
    · intro a ha
      simp only [Finset.mem_coe, Finset.coe_filter, Finset.mem_filter,
        Set.mem_setOf_eq] at ha
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem _ ha.1, ha.2⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.coe_filter, Finset.mem_filter,
        Set.mem_setOf_eq] at ha hb
      by_contra hne
      have h1 := hF1 a ha.1 b hb.1 hne
      simp only at hab
      rw [hab] at h1
      exact hb.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hb.1, h1⟩)
  have hd : Disjoint (T.filter (fun t => t ∉ S)) S :=
    Finset.disjoint_left.2 (fun x hx hxS => (Finset.mem_filter.1 hx).2 hxS)
  have hTsplit : (T.filter (fun t => t ∉ S)).card + S.card ≤ T.card := by
    have hui := Finset.card_union_add_card_inter (T.filter (fun t => t ∉ S)) S
    rw [Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.card_empty, add_zero] at hui
    rw [← hui]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hAsplit : A.card ≤ (A.filter (fun a => a / p ∈ S)).card +
      (A.filter (fun a => a / p ∉ S)).card := by
    have hU : A ⊆ A.filter (fun a => a / p ∈ S) ∪ A.filter (fun a => a / p ∉ S) := by
      intro x hx
      by_cases hxS : x / p ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hxS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hxS⟩)
    exact (Finset.card_le_card hU).trans (Finset.card_union_le _ _)
  have hpow : (h + 1) ^ (k + 1 - 1) = (h + 1) * (h + 1) ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow]
  have hSh : S.card * h ≤ h * (h + 1) ^ (k - 1) * h := Nat.mul_le_mul_right h hS
  nlinarith [hA1, hA2, hTsplit, hTcard, hSh, hAsplit]

/-! ### High-last-digit step: least-significant-digit fiber folding

Write `a = p q + u` (`u = a % p`, `q = a / p`), `p = 2h + 1`, `M = h (h + 1)^(k - 1)`.
`loPart` / `hiPart` split `A` by `u ≤ h` / `u > h`; `loFib q` / `hiFib q` are the fibers over
`q`; `Qlo` / `Qhi` are the images of `loPart` / `hiPart` under `· / p`.  Invariants:
* `Qlo` is an exact-one clique of length `k` (`M008.zk_Qlo_clique`), so `|Qlo| ≤ M + 1`;
  `T = {q : |loFib q| ≥ 2}` is self-compatible (`M008.zk_T_selfcompat`), so `|T| ≤ M`
  (`M006.self_compatible_clique_bound`);
* `Qhi` is pairwise `carriesIn = 0` (`M008.zk_Qhi_pairwise`); digit folding gives
  `|Qhi| ≤ M + 1` (`M009.zk_hiQuot_card_le`); equality forces the structure (S9)
  (`M011.zk_hiQuot_full_witness'`);
* `|loFib q| + |hiFib q'| ≤ h + 1` (`M008.zk_cross_fiber_sum`), sharpened to `≤ h` by
  `M010.zk_cross_fiber_shrunk` in presence of the (S9) witnesses;
* the numeric count `M009.zk_fold_count` gives `|A| ≤ (h + 1) M + 1`. -/

open ExactOneCarryPascalClique.Mod.M006.FiberBound
  (carryCountIn self_compatible_clique_bound)
open ExactOneCarryPascalClique.Mod.M008.HighStepLeaf
  (zk_Qlo_clique zk_Qhi_pairwise zk_cross_fiber_sum zk_T_selfcompat zk_noCarry_of_lowDigits
    zk_hiFib_card_le)
open ExactOneCarryPascalClique.Mod.M009.FiberFold
  (zk_hiQuot_card_le zk_fold_count zk_carryIn_zero_left zk_carryIn_self_of_bigDigit)
open ExactOneCarryPascalClique.Mod.M010.CrossFiberShrink
  (zk_cross_fiber_shrunk)

/-- Elements of `A` with last base-`p` digit `≤ h`. -/
private def loPart (p h : ℕ) (A : Finset ℕ) : Finset ℕ := A.filter (fun a => a % p ≤ h)

/-- Elements of `A` with last base-`p` digit `> h`. -/
private def hiPart (p h : ℕ) (A : Finset ℕ) : Finset ℕ := A.filter (fun a => ¬ a % p ≤ h)

/-- Low fiber of `A` over the truncation `q`. -/
private def loFib (p h : ℕ) (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (loPart p h A).filter (fun a => a / p = q)

/-- High fiber of `A` over the truncation `q`. -/
private def hiFib (p h : ℕ) (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (hiPart p h A).filter (fun a => a / p = q)

/-- (S1) Fiber decomposition of `|A|` (0 sorry). -/
private lemma zk_card_split (p h : ℕ) (A : Finset ℕ) :
    A.card = ∑ q ∈ (loPart p h A).image (· / p), (loFib p h A q).card +
      ∑ q ∈ (hiPart p h A).image (· / p), (hiFib p h A q).card := by
  have h1 := Finset.card_eq_sum_card_image (fun x : ℕ => x / p) (loPart p h A)
  have h2 := Finset.card_eq_sum_card_image (fun x : ℕ => x / p) (hiPart p h A)
  have h3 := Finset.sum_filter_add_sum_filter_not A (fun a => a % p ≤ h) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h3
  calc A.card = (loPart p h A).card + (hiPart p h A).card := h3.symm
    _ = _ := by rw [h1, h2]; rfl

/-- `carryCountIn` is symmetric in its two summands (0 sorry). -/
private lemma zk_carryCountIn_comm (p B a b : ℕ) :
    carryCountIn p B a b = carryCountIn p B b a :=
  ExactOneCarryPascalClique.Mod.M011.ExactOneCarryPascalClique.CloseHelper.zk_carryCountIn_comm' p B a b

/-- (S9m) Maximality of an extremal carry-in-free set (0 sorry): no `q ∉ Z` with `q < p^k`
and `carriesIn(q, z) = 0` for all `z ∈ Z` exists, since `insert q Z` would violate
`M009.zk_hiQuot_card_le`. -/
private lemma zk_hiQuot_full_maximal {p h : ℕ} (hph : 2 * h + 1 = p) (k : ℕ) (hk : 1 ≤ k)
    (Z : Finset ℕ) (hlt : ∀ z ∈ Z, z < p ^ k)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → carryCountIn p (k + 1) z z' = 0)
    (hfull : Z.card = h * (h + 1) ^ (k - 1) + 1)
    (q : ℕ) (hq : q < p ^ k) (hqZ : q ∉ Z)
    (hcomp : ∀ z ∈ Z, carryCountIn p (k + 1) q z = 0) : False :=
  ExactOneCarryPascalClique.Mod.M011.ExactOneCarryPascalClique.CloseHelper.zk_hiQuot_full_maximal' hph k hk Z hlt hZ hfull q hq hqZ hcomp

/-- (S9a) An extremal carry-in-free set contains `0` (0 sorry): for `h ≥ 1` every `z ∈ Z`
has a partner `z' ≠ z`, so `z % p + 1 < p` (no level-1 carry), hence `carriesIn(0, z) = 0`
and maximality (S9m) puts `0` in `Z`. -/
private lemma zk_hiQuot_full_zero {p h : ℕ} (hph : 2 * h + 1 = p) (k : ℕ) (hk : 1 ≤ k)
    (Z : Finset ℕ) (hlt : ∀ z ∈ Z, z < p ^ k)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → carryCountIn p (k + 1) z z' = 0)
    (hfull : Z.card = h * (h + 1) ^ (k - 1) + 1) :
    0 ∈ Z :=
  ExactOneCarryPascalClique.Mod.M011.ExactOneCarryPascalClique.CloseHelper.zk_hiQuot_full_zero' hph k hk Z hlt hZ hfull

/-- (S9) Equality structure of the digit folding (0 sorry): `0 ∈ Z` by (S9a); a `q ∈ Z` with
a digit `> h` carries against itself with carry-in one (`M009.zk_carryIn_self_of_bigDigit`),
and a `q ∉ Z` with `q < p^k` carries with carry-in one against some `z ∈ Z` by maximality
(S9m). -/
private lemma zk_hiQuot_full_witness {p h : ℕ} (hph : 2 * h + 1 = p) (k : ℕ) (hk : 1 ≤ k)
    (Z : Finset ℕ) (hlt : ∀ z ∈ Z, z < p ^ k)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → carryCountIn p (k + 1) z z' = 0)
    (hfull : Z.card = h * (h + 1) ^ (k - 1) + 1) :
    0 ∈ Z ∧ ∀ q, q < p ^ k → (∃ i < k, h < q / p ^ i % p) →
      ∃ q' ∈ Z, 1 ≤ carryCountIn p (k + 1) q q' :=
  ExactOneCarryPascalClique.Mod.M011.ExactOneCarryPascalClique.CloseHelper.zk_hiQuot_full_witness' hph k hk Z hlt hZ hfull

/-- Inductive step, high-last-digit case: assembly of (S1)–(S11) (no `sorry` here). -/
private lemma zk_step_high (p k : ℕ) (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k)
    (ih : ∀ B : Finset ℕ, IsExactOnePascalClique p k B →
      B.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1)
    (A : Finset ℕ) (hA : IsExactOnePascalClique p (k + 1) A)
    (hH : ∃ a ∈ A, (p - 1) / 2 < a % p) :
    A.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k + 1 - 1) + 1 := by
  have hph : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨t, ht⟩ := hodd; omega
  have hh1 : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
  have hsc := fun T hT hself => self_compatible_clique_bound p k hp hodd hk T hT hself
  rw [hh1] at ih hsc ⊢
  generalize hhdef : (p - 1) / 2 = h at ih hsc hph hH ⊢
  have hgoal : h * (h + 1) ^ (k + 1 - 1) + 1 = (h + 1) * (h * (h + 1) ^ (k - 1)) + 1 := by
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; ring
  rw [hgoal, zk_card_split p h A]
  -- quotient sets and the maximal high fiber
  have hQloC := zk_Qlo_clique hp hph k A hA
  obtain ⟨hQhi_lt, hQhi_pw⟩ := zk_Qhi_pairwise hp hph k A hA
  have hQhi_ne : ((hiPart p h A).image (· / p)).Nonempty := by
    obtain ⟨a, ha, hau⟩ := hH
    exact ⟨a / p, Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, by omega⟩, rfl⟩⟩
  obtain ⟨qm, hqm, hmax⟩ := ((hiPart p h A).image (· / p)).exists_max_image
    (fun q => (hiFib p h A q).card) hQhi_ne
  have hlo_pos : ∀ q ∈ (loPart p h A).image (· / p), 1 ≤ (loFib p h A q).card := by
    intro q hq
    obtain ⟨a, ha, haq⟩ := Finset.mem_image.1 hq
    exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, haq⟩⟩
  have hhM : h ≤ h * (h + 1) ^ (k - 1) :=
    Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos h) _)
  refine zk_fold_count h (h * (h + 1) ^ (k - 1)) (hiFib p h A qm).card
    (zk_hiFib_card_le hph A qm) hhM _ _ (fun q => (loFib p h A q).card)
    (fun q => (hiFib p h A q).card) hmax
    (fun q _ => zk_cross_fiber_sum hp hph k A hA q qm)
    (ih _ hQloC) ?_ (zk_hiQuot_card_le hph k hk _ hQhi_lt hQhi_pw) ?_
  · -- `T` is a self-compatible exact-one clique of length `k`
    refine hsc _ ⟨fun a ha => hQloC.1 a (Finset.mem_filter.1 ha).1,
      fun a ha b hb => hQloC.2 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1⟩ ?_
    intro t ht
    exact zk_T_selfcompat hp hph k A hA t (Finset.mem_filter.1 ht).2
  · intro hfull
    obtain ⟨h0, hwit⟩ := zk_hiQuot_full_witness hph k hk _ hQhi_lt hQhi_pw hfull
    -- every low truncation with a digit `> h` loses a slot
    have hbig : ∀ q ∈ (loPart p h A).image (· / p), (∃ i < k, h < q / p ^ i % p) →
        (loFib p h A q).card + (hiFib p h A qm).card ≤ h := by
      intro q hq hdig
      obtain ⟨q', hq', hc⟩ := hwit q (hQloC.1 q hq) hdig
      exact zk_cross_fiber_shrunk hp hph k A hA q q' h0 hq' hc qm
    refine ⟨fun q hq => ?_, fun hwh => ?_⟩
    · obtain ⟨hqlo, hq2⟩ := Finset.mem_filter.1 hq
      refine hbig q hqlo ?_
      by_contra hno
      push Not at hno
      have h1 := zk_T_selfcompat hp hph k A hA q hq2
      rw [zk_noCarry_of_lowDigits hph k q q hno hno] at h1
      exact absurd h1 (by norm_num)
    · rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have hlow : ∀ q ∈ (loPart p h A).image (· / p), ∀ i < k, q / p ^ i % p ≤ h := by
        intro q hq
        by_contra hno
        push Not at hno
        have := hbig q hq hno
        have := hlo_pos q hq
        omega
      have h1 := clique_carryCount_eq_one hp hQloC a ha b hb hab
      rw [zk_noCarry_of_lowDigits hph k a b (hlow a ha) (hlow b hb)] at h1
      exact absurd h1 (by norm_num)

/-- **Main Theorem:** For every odd prime `p` and every `k ≥ 1`, every subset
`A ⊆ {0, 1, …, p^k - 1}` such that `p ∣ C(a + b, a)` and `¬ (p^2 ∣ C(a + b, a))` for all distinct
`a, b ∈ A` satisfies `|A| ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1`. -/
theorem exact_one_carry_pascal_clique_bound (p k : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hk : 1 ≤ k) (A : Finset ℕ) (hA : IsExactOnePascalClique p k A) :
    A.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1 := by
  induction k, hk using Nat.le_induction generalizing A with
  | base =>
      simpa using zk_base_k_one p hp hodd A hA
  | succ k hk ih =>
      by_cases hH : ∃ a ∈ A, (p - 1) / 2 < a % p
      · exact zk_step_high p k hp hodd hk ih A hA hH
      · push Not at hH
        exact zk_step_low p k hp hodd hk ih
          (fun T hT hself => zk_self_compatible_clique_bound p k hp hodd hk T hT hself) A hA hH


end ExactOneCarryPascalClique
