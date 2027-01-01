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
public import ExactOneCarryPascalClique.M007
public import ExactOneCarryPascalClique.M008
public import ExactOneCarryPascalClique.M009
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M010
open _root_.ExactOneCarryPascalClique

/-!
# sharpened cross-fiber sum (`zk_cross_fiber_shrunk`, S6)

Proves (S6) `zk_cross_fiber_shrunk`, which `zk_step_high` in `Main.lean` calls.  The definitions
`loPart` / `hiPart` / `loFib` / `hiFib` of `Main.lean` are unfolded in its statement.

Mechanism.  Let `F` be the last digits of the low fiber over `q` and `U` those of the high
fiber over `q''`.
* The witness `c₀ ∈ A` with `c₀ / p = 0` and last digit `> h` forbids digit `0` in `F`:
  a non-carrying last digit would give `carries(q, 0) = 1`, but `carries(q, 0) = 0`.
* The witness `c' ∈ A` over `q'`, with last digit `> h` and `carriesIn(q, q') ≥ 1`, forbids a
  carrying last digit, which would give `carries = carriesIn(q, q') + 1 ≥ 2`; since `h` plus a
  digit `> h` carries, every `x ∈ F` has `x ≤ h - 1`.
* A low/high pair over `(q, q'')` either never carries (`carries(q, q'') = 1`) or always
  carries (`carriesIn(q, q'') = 0`), since `carries ≤ carriesIn`.
The interval count `fiber_sum_inner` inside `[1, h - 1] × (h, p)` then gives `|F| + |U| ≤ h`.
-/

namespace CrossFiberShrink

open ExactOneCarryPascalClique
open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique
  (carryCount clique_carryCount_eq_one)
open ExactOneCarryPascalClique.Mod.M006.FiberBound
  (carryCountIn carryCount_shift_carry carryCount_le_carryCountIn)
open ExactOneCarryPascalClique.Mod.M003.DigitShift (carryCount_shift)
open ExactOneCarryPascalClique.Mod.M008.HighStepLeaf
  (card_image_mod_of_div_eq)

/-- Adding `0` never carries. -/
theorem carryCount_zero_right (p B q : ℕ) (hp0 : 0 < p) : carryCount p B q 0 = 0 := by
  unfold carryCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rw [Nat.zero_mod, add_zero, not_le]
  exact Nat.mod_lt _ (pow_pos hp0 i)

/-- One-digit interval count inside `[1, h - 1] × (h, p)`: a digit set `F ⊆ [1, h - 1]` and a
digit set `U ⊆ (h, p)` whose cross sums are uniformly `< p` or uniformly `≥ p` have
`|F| + |U| ≤ h`. -/
theorem fiber_sum_inner {p h : ℕ} (hph : 2 * h + 1 = p) (F U : Finset ℕ)
    (hF : ∀ x ∈ F, 1 ≤ x ∧ x + 1 ≤ h) (hU : ∀ u ∈ U, h < u ∧ u < p)
    (hns : ∀ x ∈ F, ∀ y ∈ F, ∀ u ∈ U, ∀ v ∈ U, ¬ (x + u < p ∧ p ≤ y + v)) :
    F.card + U.card ≤ h := by
  have hUle : U.card ≤ h := by
    calc U.card ≤ (Finset.Ioo h p).card :=
          Finset.card_le_card (fun u hu => Finset.mem_Ioo.2 (hU u hu))
      _ = h := by rw [Nat.card_Ioo]; omega
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hFe, Finset.card_empty]
    omega
  rcases U.eq_empty_or_nonempty with hUe | hUne
  · have hFc : F.card ≤ (Finset.Icc 1 (h - 1)).card := by
      apply Finset.card_le_card
      intro x hx
      have := hF x hx
      rw [Finset.mem_Icc]
      omega
    rw [Nat.card_Icc] at hFc
    rw [hUe, Finset.card_empty]
    omega
  have hx0 := F.min'_mem hFne
  have hu0 := U.min'_mem hUne
  by_cases hc : F.min' hFne + U.min' hUne < p
  · have ha := F.max'_mem hFne
    have hb := U.max'_mem hUne
    have hab : F.max' hFne + U.max' hUne < p := by
      by_contra hge
      exact hns _ hx0 _ ha _ hu0 _ hb ⟨hc, by omega⟩
    have hFc : F.card ≤ (Finset.Icc 1 (F.max' hFne)).card := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨(hF x hx).1, F.le_max' x hx⟩
    have hUc : U.card ≤ (Finset.Ioc h (U.max' hUne)).card := by
      apply Finset.card_le_card
      intro u hu
      rw [Finset.mem_Ioc]
      exact ⟨(hU u hu).1, U.le_max' u hu⟩
    rw [Nat.card_Icc] at hFc
    rw [Nat.card_Ioc] at hUc
    have := hU _ hb
    omega
  · have hFc : F.card ≤ (Finset.Icc (F.min' hFne) (h - 1)).card := by
      apply Finset.card_le_card
      intro x hx
      have := hF x hx
      rw [Finset.mem_Icc]
      exact ⟨F.min'_le x hx, by omega⟩
    have hUc : U.card ≤ (Finset.Ico (U.min' hUne) p).card := by
      apply Finset.card_le_card
      intro u hu
      rw [Finset.mem_Ico]
      exact ⟨U.min'_le u hu, (hU u hu).2⟩
    rw [Nat.card_Icc] at hFc
    rw [Nat.card_Ico] at hUc
    have := hF _ hx0
    omega

/-- (S6) Sharpened cross-fiber sum in the presence of the witnesses `0 ∈ Qhi` and
`q' ∈ Qhi` with `carriesIn(q, q') ≥ 1`. -/
theorem zk_cross_fiber_shrunk {p h : ℕ} (hp : p.Prime) (hph : 2 * h + 1 = p) (k : ℕ)
    (A : Finset ℕ) (hA : IsExactOnePascalClique p (k + 1) A) (q q' : ℕ)
    (h0 : 0 ∈ (A.filter (fun a => ¬ a % p ≤ h)).image (· / p))
    (hq' : q' ∈ (A.filter (fun a => ¬ a % p ≤ h)).image (· / p))
    (hc : 1 ≤ carryCountIn p (k + 1) q q') (q'' : ℕ) :
    ((A.filter (fun a => a % p ≤ h)).filter (fun a => a / p = q)).card +
      ((A.filter (fun a => ¬ a % p ≤ h)).filter (fun a => a / p = q'')).card ≤ h := by
  have hp0 : 0 < p := hp.pos
  have hLmem : ∀ a ∈ (A.filter (fun a => a % p ≤ h)).filter (fun a => a / p = q),
      a ∈ A ∧ a % p ≤ h ∧ a / p = q := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_filter] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2⟩
  have hHmem : ∀ c ∈ (A.filter (fun a => ¬ a % p ≤ h)).filter (fun a => a / p = q''),
      c ∈ A ∧ ¬ c % p ≤ h ∧ c / p = q'' := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_filter] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  obtain ⟨c₀, hc₀, hc₀q⟩ := Finset.mem_image.1 h0
  obtain ⟨hc₀A, hc₀h⟩ := Finset.mem_filter.1 hc₀
  obtain ⟨c₁, hc₁, hc₁q⟩ := Finset.mem_image.1 hq'
  obtain ⟨hc₁A, hc₁h⟩ := Finset.mem_filter.1 hc₁
  have hc₀q' : c₀ / p = 0 := hc₀q
  have hc₁q' : c₁ / p = q' := hc₁q
  rw [← card_image_mod_of_div_eq _ (fun a ha => (hLmem a ha).2.2),
    ← card_image_mod_of_div_eq _ (fun c hc => (hHmem c hc).2.2)]
  apply fiber_sum_inner hph
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨haA, hal, haq⟩ := hLmem a ha
    have hlo : 1 ≤ a % p := by
      by_contra hz
      have hz0 : a % p = 0 := by omega
      have hac : a ≠ c₀ := fun e => by subst e; exact hc₀h hal
      have h1 : carryCount p (k + 2) a c₀ = 1 :=
        clique_carryCount_eq_one hp hA a haA c₀ hc₀A hac
      have hsh := carryCount_shift hp0 k (a / p) (c₀ / p) (a % p) (c₀ % p)
        (by rw [hz0, zero_add]; exact Nat.mod_lt _ hp0)
      rw [Nat.div_add_mod, Nat.div_add_mod, hc₀q', carryCount_zero_right _ _ _ hp0] at hsh
      omega
    have hhi : a % p + 1 ≤ h := by
      by_contra hbig
      have hac : a ≠ c₁ := fun e => by subst e; exact hc₁h hal
      have h1 : carryCount p (k + 2) a c₁ = 1 :=
        clique_carryCount_eq_one hp hA a haA c₁ hc₁A hac
      have hsh := carryCount_shift_carry hp0 k (a / p) (c₁ / p) (a % p) (c₁ % p)
        (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (by omega)
      rw [Nat.div_add_mod, Nat.div_add_mod, haq, hc₁q'] at hsh
      omega
    exact ⟨hlo, hhi⟩
  · intro u hu
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
    have := (hHmem c hc).2.1
    exact ⟨by omega, Nat.mod_lt _ hp0⟩
  · intro x hx y hy u hu v hv hxy
    obtain ⟨hxu, hyv⟩ := hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨haA, hal, haq⟩ := hLmem a ha
    obtain ⟨hbA, hbl, hbq⟩ := hLmem b hb
    obtain ⟨hcA, hch, hcq⟩ := hHmem c hc
    obtain ⟨hdA, hdh, hdq⟩ := hHmem d hd
    have hac : a ≠ c := fun e => by subst e; exact hch hal
    have hbd : b ≠ d := fun e => by subst e; exact hdh hbl
    have h1 : carryCount p (k + 2) a c = 1 := clique_carryCount_eq_one hp hA a haA c hcA hac
    have h2 : carryCount p (k + 2) b d = 1 := clique_carryCount_eq_one hp hA b hbA d hdA hbd
    have s1 := carryCount_shift hp0 k (a / p) (c / p) (a % p) (c % p) hxu
    have s2 := carryCount_shift_carry hp0 k (b / p) (d / p) (b % p) (d % p)
      (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hyv
    rw [Nat.div_add_mod, Nat.div_add_mod, haq, hcq] at s1
    rw [Nat.div_add_mod, Nat.div_add_mod, hbq, hdq] at s2
    have hle := carryCount_le_carryCountIn p (k + 1) q q''
    omega

end CrossFiberShrink
