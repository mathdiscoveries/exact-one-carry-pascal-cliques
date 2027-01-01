/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactOneCarryPascalClique.Defs
public import ExactOneCarryPascalClique.M001
public import ExactOneCarryPascalClique.M002
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M003
open _root_.ExactOneCarryPascalClique

/-!
# Digit-shift for carry counts

If the last digits `u, u'` of `p t + u` and `p t' + u'` satisfy `u + u' < p`, then there is no
carry at digit 0 and the carries of the sum are exactly the carries of `t + t'`, shifted by
one level (`carryCount_shift`). `M006`, `M008`, `M009` and `M010` use this theorem. For the
low-last-digit steps `zk_self_compatible_step_low` and `zk_step_low`, `Main.lean` proves the
same shift again as the private `zk_carryCount_shift`; it does not use `step_low` below.
-/

namespace DigitShift

open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique

lemma mod_pow_succ_shift {p : ℕ} (hp : 0 < p) (t u i : ℕ) (hu : u < p) :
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

lemma level_shift {p x y u u' Q : ℕ} (hu : u + u' < p) :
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
theorem carryCount_shift {p : ℕ} (hp : 0 < p) (k t t' u u' : ℕ) (hu : u + u' < p) :
    carryCount p (k + 2) (p * t + u) (p * t' + u') = carryCount p (k + 1) t t' := by
  have hu1 : u < p := by omega
  have hu2 : u' < p := by omega
  unfold carryCount
  symm
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [mod_pow_succ_shift hp t u i hu1, mod_pow_succ_shift hp t' u' i hu2, pow_succ']
    exact (level_shift hu).2 hi.2
  · intro a _ b _ h
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [mod_pow_succ_shift hp t u i hu1, mod_pow_succ_shift hp t' u' i hu2, pow_succ'] at hj
    have hlev := (level_shift hu).1 hj.2
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, by omega⟩, hlev⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp only [pow_zero, Nat.mod_one] at hlev
      omega
    · exact h0

/-- **Inductive step, low-last-digit case.** If every element of an exact-one clique in
`[0, p^(k+1))` has last digit `≤ h`, where `p = 2h + 1`, then given the bound
`f(k) = h (h+1)^(k-1) + 1` for `k`-digit cliques and the self-compatible bound
`h (h+1)^(k-1)`, we get `|A| ≤ f(k+1)`.
Proof: truncations `T = A / p` form a `k`-digit clique; fibers over non-self-compatible
truncations are singletons, all fibers have size `≤ h + 1`; so `|A| ≤ |T| + h |S|`,
where `S` is the set of self-compatible truncations.
`Main.lean` proves this step again as the private `zk_step_low`. -/
theorem step_low (p k : ℕ) (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k)
    (ih : ∀ B : Finset ℕ, ExactOneCarryPascalClique.IsExactOnePascalClique p k B →
      B.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1) + 1)
    (hsc : ∀ T : Finset ℕ, ExactOneCarryPascalClique.IsExactOnePascalClique p k T →
      (∀ t ∈ T, carryCount p (k + 1) t t = 1) →
      T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (k - 1))
    (A : Finset ℕ) (hA : ExactOneCarryPascalClique.IsExactOnePascalClique p (k + 1) A)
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
    have hs := carryCount_shift hp0 k (a / p) (b / p) (a % p) (b % p)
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
  have hcl : ∀ U ⊆ T, ExactOneCarryPascalClique.IsExactOnePascalClique p k U := by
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

end DigitShift
