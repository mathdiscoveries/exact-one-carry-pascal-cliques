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
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M008
open _root_.ExactOneCarryPascalClique

/-!
# Digit lemmas for `zk_step_high` (least-significant-digit fiber folding)

`zk_step_high` in `Main.lean` uses (S2) `zk_Qlo_clique`, (S3) `zk_T_selfcompat`,
(S4) `zk_Qhi_pairwise`, (S5) `zk_cross_fiber_sum`, (S7) `zk_noCarry_of_lowDigits` and
(S11) `zk_hiFib_card_le`.  Where the definitions of `Main.lean` occur, they are unfolded here:
* `loPart p h A = A.filter (fun a => a % p ≤ h)`, `hiPart p h A = A.filter (fun a => ¬ a % p ≤ h)`;
* `loFib p h A q = (loPart p h A).filter (fun a => a / p = q)`, similarly `hiFib`.

The proofs use three kinds of argument:
* (S2), (S3), (S4) and (S5) write `a = p (a / p) + a % p` and apply a shift identity:
  `M003.carryCount_shift` where the last digits do not carry (S2, S3, S5), and
  `M006.carryCount_shift_carry` where they carry (S4, S5).  (S5) then counts last digits with
  `M006.fiber_sum`.
* (S7) uses no shift identity.  Induction on `i` gives the residue inequality
  `q % p^i + q' % p^i + 1 ≤ p^i` for all `i ≤ k`, so no level `1 ≤ i ≤ k` carries.
* (S11) uses no shift identity either.  On one high fiber the map `a ↦ a % p` is injective
  (`card_image_mod_of_div_eq`) and its values lie in the interval `(h, p)`, which has `h`
  elements.
-/

namespace HighStepLeaf

open ExactOneCarryPascalClique
open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique
  (carryCount clique_carryCount_eq_one exactPrimePowerDvd_choose_iff log_add_lt_of_lt_pow)
open ExactOneCarryPascalClique.Mod.M006.FiberBound
  (carryCountIn carryCount_shift_carry carryCount_le_carryCountIn fiber_sum)
open ExactOneCarryPascalClique.Mod.M003.DigitShift (carryCount_shift)

/-- Truncating the last base-`p` digit lowers the length by one. -/
theorem div_lt_pow_of_lt_pow_succ {p k a : ℕ} (hp : 0 < p) (ha : a < p ^ (k + 1)) :
    a / p < p ^ k := by
  rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]
  exact ha

/-- On a set with constant truncation `a / p`, the last digit `a % p` is injective. -/
theorem card_image_mod_of_div_eq {p q : ℕ} (S : Finset ℕ) (hS : ∀ a ∈ S, a / p = q) :
    (S.image (· % p)).card = S.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have hab' : a % p = b % p := hab
  rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, hS a ha, hS b hb, hab']

/-- (S4) High truncations are pairwise carry-free with carry-in one. -/
theorem zk_Qhi_pairwise {p h : ℕ} (hp : p.Prime) (hph : 2 * h + 1 = p) (k : ℕ)
    (A : Finset ℕ) (hA : IsExactOnePascalClique p (k + 1) A) :
    (∀ z ∈ (A.filter (fun a => ¬ a % p ≤ h)).image (· / p), z < p ^ k) ∧
    (∀ z ∈ (A.filter (fun a => ¬ a % p ≤ h)).image (· / p),
      ∀ z' ∈ (A.filter (fun a => ¬ a % p ≤ h)).image (· / p), z ≠ z' →
      carryCountIn p (k + 1) z z' = 0) := by
  have hp0 : 0 < p := hp.pos
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact div_lt_pow_of_lt_pow_succ hp0 (hA.1 a (Finset.mem_filter.1 ha).1)
  · intro z hz z' hz' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨haA, hau⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbA, hbu⟩ := Finset.mem_filter.1 hb
    have hab : a ≠ b := fun e => hne (by rw [e])
    have h1 : carryCount p (k + 2) a b = 1 := clique_carryCount_eq_one hp hA a haA b hbA hab
    have hsh := carryCount_shift_carry hp0 k (a / p) (b / p) (a % p) (b % p)
      (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (by omega)
    rw [Nat.div_add_mod, Nat.div_add_mod] at hsh
    omega

/-- (S11) A high fiber has at most `h` elements. -/
theorem zk_hiFib_card_le {p h : ℕ} (hph : 2 * h + 1 = p) (A : Finset ℕ) (q : ℕ) :
    ((A.filter (fun a => ¬ a % p ≤ h)).filter (fun a => a / p = q)).card ≤ h := by
  have hp0 : 0 < p := by omega
  have hq : ∀ a ∈ (A.filter (fun a => ¬ a % p ≤ h)).filter (fun a => a / p = q), a / p = q :=
    fun a ha => (Finset.mem_filter.1 ha).2
  rw [← card_image_mod_of_div_eq _ hq]
  calc _ ≤ (Finset.Ioo h p).card := by
        apply Finset.card_le_card
        intro u hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
        have hah := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2
        rw [Finset.mem_Ioo]
        exact ⟨by omega, Nat.mod_lt _ hp0⟩
    _ = h := by simp; omega

/-- (S3) Big low fibers sit over self-compatible truncations. -/
theorem zk_T_selfcompat {p h : ℕ} (hp : p.Prime) (hph : 2 * h + 1 = p) (k : ℕ)
    (A : Finset ℕ) (hA : IsExactOnePascalClique p (k + 1) A) (q : ℕ)
    (hq : 2 ≤ ((A.filter (fun a => a % p ≤ h)).filter (fun a => a / p = q)).card) :
    carryCount p (k + 1) q q = 1 := by
  have hp0 : 0 < p := hp.pos
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hq
  rw [Finset.mem_filter, Finset.mem_filter] at ha hb
  have h1 : carryCount p (k + 2) a b = 1 :=
    clique_carryCount_eq_one hp hA a ha.1.1 b hb.1.1 hab
  have hsh := carryCount_shift hp0 k (a / p) (b / p) (a % p) (b % p) (by omega)
  rw [Nat.div_add_mod, Nat.div_add_mod, ha.2, hb.2] at hsh
  rw [← hsh, h1]

/-- (S2) Low truncations form an exact-one clique of length `k`. -/
theorem zk_Qlo_clique {p h : ℕ} (hp : p.Prime) (hph : 2 * h + 1 = p) (k : ℕ)
    (A : Finset ℕ) (hA : IsExactOnePascalClique p (k + 1) A) :
    IsExactOnePascalClique p k ((A.filter (fun a => a % p ≤ h)).image (· / p)) := by
  have hp0 : 0 < p := hp.pos
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact div_lt_pow_of_lt_pow_succ hp0 (hA.1 a (Finset.mem_filter.1 ha).1)
  · intro z hz z' hz' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz'
    rw [Finset.mem_filter] at ha hb
    have hab : a ≠ b := fun e => hne (by rw [e])
    have h1 : carryCount p (k + 2) a b = 1 := clique_carryCount_eq_one hp hA a ha.1 b hb.1 hab
    have hsh := carryCount_shift hp0 k (a / p) (b / p) (a % p) (b % p) (by omega)
    rw [Nat.div_add_mod, Nat.div_add_mod] at hsh
    rw [exactPrimePowerDvd_choose_iff hp (log_add_lt_of_lt_pow hp.two_le
      (div_lt_pow_of_lt_pow_succ hp0 (hA.1 a ha.1))
      (div_lt_pow_of_lt_pow_succ hp0 (hA.1 b hb.1)))]
    rw [← hsh, h1]

/-- (S7) Numbers whose first `k` digits are all `≤ h` add without carries at levels `≤ k`. -/
theorem zk_noCarry_of_lowDigits {p h : ℕ} (hph : 2 * h + 1 = p) (k q q' : ℕ)
    (hq : ∀ i < k, q / p ^ i % p ≤ h) (hq' : ∀ i < k, q' / p ^ i % p ≤ h) :
    carryCount p (k + 1) q q' = 0 := by
  have key : ∀ i, i ≤ k → q % p ^ i + q' % p ^ i + 1 ≤ p ^ i := by
    intro i
    induction i with
    | zero => intro _; simp [Nat.mod_one]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hd : q / p ^ i % p + q' / p ^ i % p ≤ 2 * h := by
        have := hq i (by omega)
        have := hq' i (by omega)
        omega
      have h2 : p ^ i * (q / p ^ i % p + q' / p ^ i % p) ≤ p ^ i * (2 * h) :=
        Nat.mul_le_mul_left _ hd
      have h3 : p ^ (i + 1) = p ^ i * (2 * h) + p ^ i := by
        rw [pow_succ, ← hph]; ring
      rw [mul_add] at h2
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h3]
      omega
  unfold carryCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  have := key i (by omega)
  omega

/-- (S5) Cross-fiber sum: a low fiber and a high fiber share at most `h + 1` digit slots. -/
theorem zk_cross_fiber_sum {p h : ℕ} (hp : p.Prime) (hph : 2 * h + 1 = p) (k : ℕ)
    (A : Finset ℕ) (hA : IsExactOnePascalClique p (k + 1) A) (q q' : ℕ) :
    ((A.filter (fun a => a % p ≤ h)).filter (fun a => a / p = q)).card +
      ((A.filter (fun a => ¬ a % p ≤ h)).filter (fun a => a / p = q')).card ≤ h + 1 := by
  have hp0 : 0 < p := hp.pos
  have hLmem : ∀ a ∈ (A.filter (fun a => a % p ≤ h)).filter (fun a => a / p = q),
      a ∈ A ∧ a % p ≤ h ∧ a / p = q := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_filter] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2⟩
  have hHmem : ∀ c ∈ (A.filter (fun a => ¬ a % p ≤ h)).filter (fun a => a / p = q'),
      c ∈ A ∧ ¬ c % p ≤ h ∧ c / p = q' := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_filter] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  rw [← card_image_mod_of_div_eq _ (fun a ha => (hLmem a ha).2.2),
    ← card_image_mod_of_div_eq _ (fun c hc => (hHmem c hc).2.2)]
  apply fiber_sum hph
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact (hLmem a ha).2.1
  · intro u hu
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
    have := (hHmem c hc).2.1
    exact ⟨by omega, Nat.mod_lt _ hp0⟩
  · intro x hx y hy u hu hxy
    obtain ⟨hxu, hyu⟩ := hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨haA, hal, haq⟩ := hLmem a ha
    obtain ⟨hbA, hbl, hbq⟩ := hLmem b hb
    obtain ⟨hcA, hch, hcq⟩ := hHmem c hc
    have hac : a ≠ c := fun e => by subst e; exact hch hal
    have hbc : b ≠ c := fun e => by subst e; exact hch hbl
    have h1 : carryCount p (k + 2) a c = 1 := clique_carryCount_eq_one hp hA a haA c hcA hac
    have h2 : carryCount p (k + 2) b c = 1 := clique_carryCount_eq_one hp hA b hbA c hcA hbc
    have s1 := carryCount_shift hp0 k (a / p) (c / p) (a % p) (c % p) hxu
    have s2 := carryCount_shift_carry hp0 k (b / p) (c / p) (b % p) (c % p)
      (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hyu
    rw [Nat.div_add_mod, Nat.div_add_mod, haq, hcq] at s1
    rw [Nat.div_add_mod, Nat.div_add_mod, hbq, hcq] at s2
    have hle := carryCount_le_carryCountIn p (k + 1) q q'
    omega

end HighStepLeaf
