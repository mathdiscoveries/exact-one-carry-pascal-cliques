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
public import ExactOneCarryPascalClique.M010
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M011
open _root_.ExactOneCarryPascalClique

/-!
# Digit-folding equality witness and `k = 1` base helpers

Closes the leaf chain used by `zk_step_high` in `Main.lean`:
* `zk_carryCountIn_comm'`, `zk_hiQuot_full_maximal'`, `zk_hiQuot_full_zero'`,
  `zk_hiQuot_full_witness'` (the skeleton's (S9m)/(S9a)/(S9) with the unknown constant
  `Finset.exists_ne_of_one_lt_card` replaced by Mathlib's `Finset.exists_mem_ne`);
* `zk_base_k_one'`, `zk_self_compatible_one'` (the `k = 1` / `m = 1` bases), promoted so
  `frontier/SpecialCases.lean` needs no local helper copies.
-/

@[expose] public section

namespace ExactOneCarryPascalClique

namespace CloseHelper

open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique
  (carryCount clique_carryCount_eq_one)
open ExactOneCarryPascalClique.Mod.M006.FiberBound (carryCountIn)
open ExactOneCarryPascalClique.Mod.M009.FiberFold
  (zk_hiQuot_card_le zk_carryIn_zero_left zk_carryIn_self_of_bigDigit)

/-- `carryCountIn` is symmetric in its two summands. -/
theorem zk_carryCountIn_comm' (p B a b : ℕ) :
    carryCountIn p B a b = carryCountIn p B b a := by
  unfold carryCountIn
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [add_comm (a % p ^ i)]

/-- (S9m) Maximality of an extremal carry-in-free set: no `q ∉ Z`, `q < p^k`, has
`carriesIn(q, z) = 0` for all `z ∈ Z`, since `insert q Z` would violate
`M009.zk_hiQuot_card_le`. -/
theorem zk_hiQuot_full_maximal' {p h : ℕ} (hph : 2 * h + 1 = p) (k : ℕ) (hk : 1 ≤ k)
    (Z : Finset ℕ) (hlt : ∀ z ∈ Z, z < p ^ k)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → carryCountIn p (k + 1) z z' = 0)
    (hfull : Z.card = h * (h + 1) ^ (k - 1) + 1)
    (q : ℕ) (hq : q < p ^ k) (hqZ : q ∉ Z)
    (hcomp : ∀ z ∈ Z, carryCountIn p (k + 1) q z = 0) : False := by
  have hle := zk_hiQuot_card_le hph k hk (insert q Z) ?_ ?_
  · rw [Finset.card_insert_of_notMem hqZ, hfull] at hle
    omega
  · intro z hz
    rcases Finset.mem_insert.1 hz with h1 | hz
    · rw [h1]; exact hq
    · exact hlt z hz
  · intro z hz z' hz' hne
    rcases Finset.mem_insert.1 hz with h1 | hz <;>
      rcases Finset.mem_insert.1 hz' with h2 | hz'
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]; exact hcomp z' hz'
    · rw [h2, zk_carryCountIn_comm']; exact hcomp z hz
    · exact hZ z hz z' hz' hne

/-- (S9a) An extremal carry-in-free set contains `0`: for `h ≥ 1` every `z ∈ Z` has a partner
`z' ≠ z`, so `z % p + 1 < p` (no level-1 carry-in), hence `carriesIn(0, z) = 0` and
maximality (S9m) puts `0` in `Z`. -/
theorem zk_hiQuot_full_zero' {p h : ℕ} (hph : 2 * h + 1 = p) (k : ℕ) (hk : 1 ≤ k)
    (Z : Finset ℕ) (hlt : ∀ z ∈ Z, z < p ^ k)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → carryCountIn p (k + 1) z z' = 0)
    (hfull : Z.card = h * (h + 1) ^ (k - 1) + 1) :
    0 ∈ Z := by
  by_contra h0
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · have hne : Z.Nonempty := by rw [← Finset.card_pos, hfull]; omega
    obtain ⟨z, hz⟩ := hne
    have hp1 : p = 1 := by omega
    have hz1 := hlt z hz
    rw [hp1, one_pow] at hz1
    have hz0 : z = 0 := by omega
    exact h0 (hz0 ▸ hz)
  · refine zk_hiQuot_full_maximal' hph k hk Z hlt hZ hfull 0 (pow_pos (by omega) k) h0 ?_
    intro z hz
    apply zk_carryIn_zero_left (by omega) k z
    have hM : h ≤ h * (h + 1) ^ (k - 1) :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos h) _)
    have h2 : 1 < Z.card := by rw [hfull]; omega
    obtain ⟨z', hz', hne⟩ := Finset.exists_mem_ne h2 z
    have hc := hZ z hz z' hz' (Ne.symm hne)
    by_contra hge
    have hmem : 1 ∈ (Finset.Ico 1 (k + 1)).filter
        (fun i => p ^ i ≤ z % p ^ i + z' % p ^ i + 1) := by
      rw [Finset.mem_filter, Finset.mem_Ico, pow_one]
      exact ⟨⟨le_refl 1, by omega⟩, by omega⟩
    unfold carryCountIn at hc
    rw [Finset.card_eq_zero] at hc
    rw [hc] at hmem
    simp at hmem

/-- (S9) Equality structure of the digit folding: when the pairwise carry-in-free quotient
set `Z ⊆ [0, p^k)` attains `|Z| = h (h + 1)^(k - 1) + 1`, then `0 ∈ Z`, and every `q < p^k`
with some base-`p` digit `> h` has `carriesIn(q, q') ≥ 1` for some `q' ∈ Z`. -/
theorem zk_hiQuot_full_witness' {p h : ℕ} (hph : 2 * h + 1 = p) (k : ℕ) (hk : 1 ≤ k)
    (Z : Finset ℕ) (hlt : ∀ z ∈ Z, z < p ^ k)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → carryCountIn p (k + 1) z z' = 0)
    (hfull : Z.card = h * (h + 1) ^ (k - 1) + 1) :
    0 ∈ Z ∧ ∀ q, q < p ^ k → (∃ i < k, h < q / p ^ i % p) →
      ∃ q' ∈ Z, 1 ≤ carryCountIn p (k + 1) q q' := by
  refine ⟨zk_hiQuot_full_zero' hph k hk Z hlt hZ hfull, ?_⟩
  intro q hq hdig
  by_cases hqZ : q ∈ Z
  · exact ⟨q, hqZ, zk_carryIn_self_of_bigDigit hph k q hdig⟩
  · by_contra hno
    push_neg at hno
    exact zk_hiQuot_full_maximal' hph k hk Z hlt hZ hfull q hq hqZ
      (fun z hz => by have := hno z hz; omega)

/-- In a one-digit exact-one clique, distinct elements sum to at least `p`. -/
theorem zk_base_pair_sum' {p : ℕ} (hp : p.Prime) {A : Finset ℕ}
    (hA : IsExactOnePascalClique p 1 A) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → p ≤ a + b := by
  intro a ha b hb hab
  have h1 := clique_carryCount_eq_one hp hA a ha b hb hab
  have ha' : a < p := by simpa using hA.1 a ha
  have hb' : b < p := by simpa using hA.1 b hb
  by_contra hlt
  have hfilt : (Finset.Ico 1 (1 + 1)).filter
      (fun i => p ^ i ≤ a % p ^ i + b % p ^ i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
    intro hi
    have hi1 : i = 1 := by omega
    subst hi1
    rw [pow_one, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    omega
  unfold carryCount at h1
  rw [hfilt] at h1
  simp at h1

/-- Base case `k = 1`: digits `≤ h` pairwise sum to `< p`, so at most one of them lies in
`A`; the rest lie in `(h, p)`, which has `h` elements. -/
theorem zk_base_k_one' (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : Finset ℕ)
    (hA : IsExactOnePascalClique p 1 A) : A.card ≤ (p - 1) / 2 + 1 := by
  have hsum := zk_base_pair_sum' hp hA
  have hph : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨t, ht⟩ := hodd; omega
  set h := (p - 1) / 2 with hh
  have hlow : (A.filter (· ≤ h)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    by_contra hab
    have := hsum a ha.1 b hb.1 hab
    omega
  have hhigh : (A.filter (fun x => ¬ x ≤ h)).card ≤ h := by
    calc (A.filter (fun x => ¬ x ≤ h)).card ≤ (Finset.Ioo h p).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_Ioo] at hx ⊢
          exact ⟨by omega, by simpa using hA.1 x hx.1⟩
      _ = h := by simp; omega
  have hU : A ⊆ A.filter (· ≤ h) ∪ A.filter (fun x => ¬ x ≤ h) := by
    intro x hx
    by_cases hxh : x ≤ h <;> simp [hx, hxh] <;> omega
  have hcard : A.card ≤ (A.filter (· ≤ h)).card + (A.filter (fun x => ¬ x ≤ h)).card :=
    (Finset.card_le_card hU).trans (Finset.card_union_le _ _)
  omega

/-- One-digit carry: `carries(a, b) = 1` for one-digit `a, b` forces `a + b ≥ p`. -/
theorem zk_carry_one_digit' {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h1 : carryCount p (1 + 1) a b = 1) : p ≤ a + b := by
  by_contra hlt
  have hfilt : (Finset.Ico 1 (1 + 1)).filter
      (fun i => p ^ i ≤ a % p ^ i + b % p ^ i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
    intro hi
    have hi1 : i = 1 := by omega
    subst hi1
    rw [pow_one, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    omega
  unfold carryCount at h1
  rw [hfilt] at h1
  simp at h1

/-- Self-compatible bound, base `m = 1`: a one-digit `t` with `carries(t, t) = 1` satisfies
`2t ≥ p`, i.e. `t ∈ (h, p)`, which has `h` elements. -/
theorem zk_self_compatible_one' (p : ℕ) (hodd : Odd p) (T : Finset ℕ)
    (hT : IsExactOnePascalClique p 1 T)
    (hself : ∀ t ∈ T, carryCount p (1 + 1) t t = 1) :
    T.card ≤ (p - 1) / 2 := by
  have hph : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨t, ht⟩ := hodd; omega
  calc T.card ≤ (Finset.Ioo ((p - 1) / 2) p).card := by
        apply Finset.card_le_card
        intro t ht
        have htp : t < p := by simpa using hT.1 t ht
        have h2 := zk_carry_one_digit' htp htp (hself t ht)
        simp only [Finset.mem_Ioo]
        omega
    _ = (p - 1) / 2 := by simp; omega

end CloseHelper

end ExactOneCarryPascalClique
