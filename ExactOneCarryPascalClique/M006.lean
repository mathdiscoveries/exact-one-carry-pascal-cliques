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
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M006
open _root_.ExactOneCarryPascalClique

/-!
# Self-compatible clique bound via lowest-digit fibers

Proves the self-compatible bound `self_compatible_clique_bound`. It is used twice:
* `M007` applies it in the high-last-digit case of the induction step of
  `zk_self_compatible_clique_bound` in `Main.lean`, which supplies the hypothesis `hsc` of
  `zk_step_low`;
* `zk_step_high` in `Main.lean` applies it directly.

For `p = 2h + 1` and `m ≥ 1`, every `T ⊆ [0, p^m)` whose distinct pairs have exactly one carry
and whose elements satisfy `carries(t, t) = 1` has `|T| ≤ h (h + 1)^(m - 1)`.

Proof (induction on `m`; for `m = 1` every element lies in `(h, p)`; for `m ≥ 2` split on the
last digit `u = t % p`):
* `L` (`u ≤ h`): truncations `S = L / p` form a self-compatible clique of length `m - 1`;
* `H` (`u > h`): the truncation `z` of a high element has `z + z + 1` carry-free, and for each
  fixed last digit there are at most `h (h + 1)^(m - 2)` such `z` (`card_noCarryIn_le`);
* **fiber-sum inequality**: if `U` is the set of high last digits, every low fiber
  `F_s = {u : p s + u ∈ L}` satisfies `|F_s| + |U| ≤ h + 1`, because a low digit `x` and a high
  digit `u'` with `x + u' < p` force `carries(s, z) = 1`, while `y + u' ≥ p` forces
  `carriesIn(s, z) = 0`, and `carries ≤ carriesIn` (`fiber_sum`).
So `|T| ≤ |S| (h + 1 - |U|) + |U| h (h+1)^(m-2) ≤ h (h + 1)^(m - 1)`.
-/

namespace FiberBound

open ExactOneCarryPascalClique
open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique
  (carryCount clique_carryCount_eq_one)
open ExactOneCarryPascalClique.Mod.M003.DigitShift
  (mod_pow_succ_shift carryCount_shift)

/-- Carries at levels `1 ≤ i < B` when adding `a + b + 1` (carry-in one) in base `p`. -/
def carryCountIn (p B a b : ℕ) : ℕ :=
  ((Finset.Ico 1 B).filter fun i => p ^ i ≤ a % p ^ i + b % p ^ i + 1).card

/-- An incoming carry can only add carries. -/
theorem carryCount_le_carryCountIn (p B a b : ℕ) :
    carryCount p B a b ≤ carryCountIn p B a b := by
  unfold carryCount carryCountIn
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, by omega⟩

theorem mul_add_mod_self {p : ℕ} (t u : ℕ) (hu : u < p) : (p * t + u) % p = u := by
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

/-- Level comparison when the last digits carry (`p ≤ u + u'`). -/
theorem level_carry {p x y u u' Q : ℕ} (hu1 : u < p) (hu2 : u' < p) (huu : p ≤ u + u') :
    p * Q ≤ (p * x + u) + (p * y + u') ↔ Q ≤ x + y + 1 := by
  constructor
  · intro h
    by_contra hlt
    have h1 : x + y + 2 ≤ Q := by omega
    have h2 : p * (x + y + 2) ≤ p * Q := Nat.mul_le_mul_left _ h1
    rw [mul_add, mul_add] at h2
    omega
  · intro h
    have h2 : p * Q ≤ p * (x + y + 1) := Nat.mul_le_mul_left _ h
    rw [mul_add, mul_add, mul_one] at h2
    omega

/-- Level comparison with an incoming carry when the last digits do not carry. -/
theorem level_in {p x y u u' Q : ℕ} (hu : u + u' + 1 < p) :
    p * Q ≤ (p * x + u) + (p * y + u') + 1 ↔ Q ≤ x + y := by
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

/-- **Carry shift.** If the last digits carry, the carry count is one plus the
carry-in-one carry count of the truncations. -/
theorem carryCount_shift_carry {p : ℕ} (hp : 0 < p) (k t t' u u' : ℕ) (hu1 : u < p)
    (hu2 : u' < p) (huu : p ≤ u + u') :
    carryCount p (k + 2) (p * t + u) (p * t' + u') = carryCountIn p (k + 1) t t' + 1 := by
  unfold carryCount carryCountIn
  have hsplit : Finset.Ico 1 (k + 2) = insert 1 (Finset.Ico 2 (k + 2)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h1 : p ^ 1 ≤ (p * t + u) % p ^ 1 + (p * t' + u') % p ^ 1 := by
    rw [pow_one, mul_add_mod_self t u hu1, mul_add_mod_self t' u' hu2]
    exact huu
  rw [hsplit, Finset.filter_insert, if_pos h1, Finset.card_insert_of_notMem (by simp)]
  congr 1
  symm
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [mod_pow_succ_shift hp t u i hu1, mod_pow_succ_shift hp t' u' i hu2, pow_succ']
    exact (level_carry hu1 hu2 huu).2 hi.2
  · intro a _ b _ h
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [mod_pow_succ_shift hp t u i hu1, mod_pow_succ_shift hp t' u' i hu2, pow_succ'] at hj
    have hlev := (level_carry hu1 hu2 huu).1 hj.2
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hlev⟩

/-- **Carry-in shift.** If `u + u' + 1 < p`, the incoming carry is absorbed at the last
digit and the remaining carries are those of the truncations (carry-in zero). -/
theorem carryCountIn_shift {p : ℕ} (hp : 0 < p) (k t t' u u' : ℕ) (hu : u + u' + 1 < p) :
    carryCountIn p (k + 2) (p * t + u) (p * t' + u') = carryCount p (k + 1) t t' := by
  have hu1 : u < p := by omega
  have hu2 : u' < p := by omega
  unfold carryCount carryCountIn
  symm
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [mod_pow_succ_shift hp t u i hu1, mod_pow_succ_shift hp t' u' i hu2, pow_succ']
    exact (level_in hu).2 hi.2
  · intro a _ b _ h
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [mod_pow_succ_shift hp t u i hu1, mod_pow_succ_shift hp t' u' i hu2, pow_succ'] at hj
    have hlev := (level_in hu).1 hj.2
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, by omega⟩, hlev⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp only [pow_zero, Nat.mod_one] at hlev
      omega
    · exact h0

/-- A carry with carry-in at the last digit is counted. -/
theorem carryCountIn_pos {p : ℕ} (k t t' u u' : ℕ) (hu1 : u < p) (hu2 : u' < p)
    (huu : p ≤ u + u' + 1) : 0 < carryCountIn p (k + 2) (p * t + u) (p * t' + u') := by
  unfold carryCountIn
  apply Finset.card_pos.2
  refine ⟨1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩, ?_⟩⟩
  rw [pow_one, mul_add_mod_self t u hu1, mul_add_mod_self t' u' hu2]
  exact huu

/-- Fibers of `· / p` on a set whose last digits are `< c` have total size `≤ |image| * c`. -/
theorem card_le_image_div_mul {p c : ℕ} (W : Finset ℕ) (hc : ∀ w ∈ W, w % p < c) :
    W.card ≤ (W.image (· / p)).card * c := by
  calc W.card ≤ ((W.image (· / p)) ×ˢ Finset.range c).card := by
        apply Finset.card_le_card_of_injOn (fun a => (a / p, a % p))
        · intro a ha
          have ha' : a ∈ W := by simpa using ha
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
          exact ⟨Finset.mem_image_of_mem _ ha', hc a ha'⟩
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
            _ = p * (b / p) + b % p := by rw [hab.1, hab.2]
            _ = b := Nat.div_add_mod b p
    _ = (W.image (· / p)).card * c := by rw [Finset.card_product, Finset.card_range]

/-- Carry-free self-sums: at most `(h + 1)^n` numbers `w < p^n` have `w + w` carry-free. -/
theorem card_noCarry_le {p h : ℕ} (hph : 2 * h + 1 = p) :
    ∀ n (W : Finset ℕ), (∀ w ∈ W, w < p ^ n) → (∀ w ∈ W, carryCount p (n + 1) w w = 0) →
      W.card ≤ (h + 1) ^ n := by
  have hp0 : 0 < p := by omega
  intro n
  induction n with
  | zero =>
      intro W hlt _
      rw [pow_zero]
      apply Finset.card_le_one.2
      intro a ha b hb
      have h1 := hlt a ha
      have h2 := hlt b hb
      rw [pow_zero] at h1 h2
      omega
  | succ n ih =>
      intro W hlt hW
      have hres : ∀ w ∈ W, w % p < h + 1 ∧ carryCount p (n + 1) (w / p) (w / p) = 0 := by
        intro w hw
        have h0 := hW w hw
        by_cases hc : p ≤ w % p + w % p
        · have hs : carryCount p (n + 1 + 1) w w = carryCountIn p (n + 1) (w / p) (w / p) + 1 := by
            have := carryCount_shift_carry hp0 n (w / p) (w / p) (w % p) (w % p)
              (Nat.mod_lt w hp0) (Nat.mod_lt w hp0) hc
            rw [Nat.div_add_mod] at this
            exact this
          omega
        · have hs : carryCount p (n + 1 + 1) w w = carryCount p (n + 1) (w / p) (w / p) := by
            have := carryCount_shift hp0 n (w / p) (w / p) (w % p) (w % p) (by omega)
            rw [Nat.div_add_mod] at this
            exact this
          exact ⟨by omega, by omega⟩
      have himg : (W.image (· / p)).card ≤ (h + 1) ^ n := by
        apply ih
        · intro v hv
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
          have := hlt w hw
          rw [pow_succ'] at this
          exact Nat.div_lt_of_lt_mul this
        · intro v hv
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
          exact (hres w hw).2
      calc W.card ≤ (W.image (· / p)).card * (h + 1) :=
            card_le_image_div_mul W (fun w hw => (hres w hw).1)
        _ ≤ (h + 1) ^ n * (h + 1) := Nat.mul_le_mul_right _ himg
        _ = (h + 1) ^ (n + 1) := (pow_succ _ _).symm

/-- Carry-free self-sums with carry-in: at most `h (h + 1)^n` numbers `z < p^(n+1)` have
`z + z + 1` carry-free (last digit `< h`, remaining digits `≤ h`). -/
theorem card_noCarryIn_le {p h : ℕ} (hph : 2 * h + 1 = p) (n : ℕ) (Z : Finset ℕ)
    (hlt : ∀ z ∈ Z, z < p ^ (n + 1)) (hZ : ∀ z ∈ Z, carryCountIn p (n + 2) z z = 0) :
    Z.card ≤ h * (h + 1) ^ n := by
  have hp0 : 0 < p := by omega
  have hres : ∀ z ∈ Z, z % p < h ∧ carryCount p (n + 1) (z / p) (z / p) = 0 := by
    intro z hz
    have h0 := hZ z hz
    by_cases hc : p ≤ z % p + z % p + 1
    · have hpos : 0 < carryCountIn p (n + 2) z z := by
        have := carryCountIn_pos n (z / p) (z / p) (z % p) (z % p)
          (Nat.mod_lt z hp0) (Nat.mod_lt z hp0) hc
        rw [Nat.div_add_mod] at this
        exact this
      omega
    · have hs : carryCountIn p (n + 2) z z = carryCount p (n + 1) (z / p) (z / p) := by
        have := carryCountIn_shift hp0 n (z / p) (z / p) (z % p) (z % p) (by omega)
        rw [Nat.div_add_mod] at this
        exact this
      exact ⟨by omega, by omega⟩
  have himg : (Z.image (· / p)).card ≤ (h + 1) ^ n := by
    apply card_noCarry_le hph n
    · intro v hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      have := hlt z hz
      rw [pow_succ'] at this
      exact Nat.div_lt_of_lt_mul this
    · intro v hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      exact (hres z hz).2
  calc Z.card ≤ (Z.image (· / p)).card * h :=
        card_le_image_div_mul Z (fun z hz => (hres z hz).1)
    _ ≤ (h + 1) ^ n * h := Nat.mul_le_mul_right _ himg
    _ = h * (h + 1) ^ n := mul_comm _ _

/-- **Fiber-sum inequality.** A set `F ⊆ [0, h]` of low last digits that never straddles a
threshold `p - u'` (`u' ∈ U ⊆ (h, p)`) satisfies `|F| + |U| ≤ h + 1`. -/
theorem fiber_sum {p h : ℕ} (hph : 2 * h + 1 = p) (F U : Finset ℕ) (hF : ∀ x ∈ F, x ≤ h)
    (hU : ∀ u ∈ U, h < u ∧ u < p)
    (hns : ∀ x ∈ F, ∀ y ∈ F, ∀ u ∈ U, ¬ (x + u < p ∧ p ≤ y + u)) :
    F.card + U.card ≤ h + 1 := by
  have hUle : U.card ≤ h := by
    calc U.card ≤ (Finset.Ioo h p).card := by
          apply Finset.card_le_card
          intro u hu
          rw [Finset.mem_Ioo]
          exact hU u hu
      _ = h := by rw [Nat.card_Ioo]; omega
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hFe, Finset.card_empty]
    omega
  · have ha := F.min'_mem hFne
    have hb := F.max'_mem hFne
    have hab : F.min' hFne ≤ F.max' hFne := F.min'_le_max' hFne
    have hbh := hF _ hb
    have hFc : F.card ≤ F.max' hFne + 1 - F.min' hFne := by
      calc F.card ≤ (Finset.Icc (F.min' hFne) (F.max' hFne)).card := by
            apply Finset.card_le_card
            intro x hx
            rw [Finset.mem_Icc]
            exact ⟨F.min'_le x hx, F.le_max' x hx⟩
        _ = F.max' hFne + 1 - F.min' hFne := Nat.card_Icc _ _
    have hUc : U.card ≤ F.min' hFne + (p - F.max' hFne - h - 1) := by
      calc U.card ≤ (Finset.Ico (p - F.min' hFne) p ∪
            Finset.Ioo h (p - F.max' hFne)).card := by
            apply Finset.card_le_card
            intro u hu
            have h1 := hns _ ha _ hb u hu
            have h2 := hU u hu
            rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioo]
            omega
        _ ≤ (Finset.Ico (p - F.min' hFne) p).card +
            (Finset.Ioo h (p - F.max' hFne)).card := Finset.card_union_le _ _
        _ = F.min' hFne + (p - F.max' hFne - h - 1) := by
            rw [Nat.card_Ico, Nat.card_Ioo]
            omega
    omega

/-- **Self-compatible clique bound (carry-count form).** For `p = 2h + 1`, every
`T ⊆ [0, p^(n+1))` with exactly one carry on distinct pairs and `carries(t, t) = 1` for every
element has `|T| ≤ h (h + 1)^n`. -/
theorem sc_clique_bound_core {p h : ℕ} (hph : 2 * h + 1 = p) :
    ∀ n (T : Finset ℕ), (∀ t ∈ T, t < p ^ (n + 1)) →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → carryCount p (n + 2) a b = 1) →
      (∀ t ∈ T, carryCount p (n + 2) t t = 1) → T.card ≤ h * (h + 1) ^ n := by
  have hp0 : 0 < p := by omega
  intro n
  induction n with
  | zero =>
      intro T hlt _ hself
      have hsub : T ⊆ Finset.Ioo h p := by
        intro t ht
        have htp : t < p := by simpa using hlt t ht
        have hm : t % p = t := Nat.mod_eq_of_lt htp
        rw [Finset.mem_Ioo]
        refine ⟨?_, htp⟩
        by_contra hle
        have hs : carryCount p (0 + 2) t t = carryCount p (0 + 1) (t / p) (t / p) := by
          have := carryCount_shift hp0 0 (t / p) (t / p) (t % p) (t % p) (by omega)
          rw [Nat.div_add_mod] at this
          exact this
        have h0 : carryCount p (0 + 1) (t / p) (t / p) = 0 := by simp [carryCount]
        have h1 := hself t ht
        omega
      calc T.card ≤ (Finset.Ioo h p).card := Finset.card_le_card hsub
        _ = h * (h + 1) ^ 0 := by rw [Nat.card_Ioo, pow_zero]; omega
  | succ n ih =>
      intro T hlt hcl hself
      have hmodlt : ∀ t, t % p < p := fun t => Nat.mod_lt t hp0
      have hdivlt : ∀ t ∈ T, t / p < p ^ (n + 1) := by
        intro t ht
        have := hlt t ht
        rw [pow_succ'] at this
        exact Nat.div_lt_of_lt_mul this
      have hlow : ∀ a b, a % p + b % p < p →
          carryCount p (n + 1 + 2) a b = carryCount p (n + 2) (a / p) (b / p) := by
        intro a b hab
        have hs := carryCount_shift hp0 (n + 1) (a / p) (b / p) (a % p) (b % p) hab
        rw [Nat.div_add_mod, Nat.div_add_mod] at hs
        exact hs
      have hhigh : ∀ a b, p ≤ a % p + b % p →
          carryCount p (n + 1 + 2) a b = carryCountIn p (n + 2) (a / p) (b / p) + 1 := by
        intro a b hab
        have hs := carryCount_shift_carry hp0 (n + 1) (a / p) (b / p) (a % p) (b % p)
          (hmodlt a) (hmodlt b) hab
        rw [Nat.div_add_mod, Nat.div_add_mod] at hs
        exact hs
      set L := T.filter (fun t => t % p ≤ h) with hL
      set H := T.filter (fun t => ¬ t % p ≤ h) with hH
      set U := H.image (· % p) with hU
      set S := L.image (· / p) with hS
      -- the low truncations form a self-compatible clique of length `n + 1`
      have hS_card : S.card ≤ h * (h + 1) ^ n := by
        apply ih S
        · intro s hs
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
          exact hdivlt a (Finset.mem_filter.1 ha).1
        · intro s hs s' hs' hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs'
          have hab : a ≠ b := fun e => hne (by rw [e])
          rw [Finset.mem_filter] at ha hb
          rw [← hlow a b (by omega)]
          exact hcl a ha.1 b hb.1 hab
        · intro s hs
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
          rw [Finset.mem_filter] at ha
          rw [← hlow a a (by omega)]
          exact hself a ha.1
      -- high truncations have `z + z + 1` carry-free
      have hHz : ∀ t ∈ H, carryCountIn p (n + 2) (t / p) (t / p) = 0 := by
        intro t ht
        rw [Finset.mem_filter] at ht
        have h1 := hhigh t t (by omega)
        have h2 := hself t ht.1
        omega
      have hH_card : H.card ≤ U.card * (h * (h + 1) ^ n) := by
        calc H.card = ∑ u ∈ U, (H.filter fun x => x % p = u).card :=
              Finset.card_eq_sum_card_image _ _
          _ ≤ U.card • (h * (h + 1) ^ n) := by
              apply Finset.sum_le_card_nsmul
              intro u _
              have hinj : Set.InjOn (· / p) ((H.filter fun x => x % p = u : Finset ℕ) :
                  Set ℕ) := by
                intro a ha b hb hab
                rw [Finset.mem_coe, Finset.mem_filter] at ha hb
                have hab' : a / p = b / p := hab
                calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
                  _ = p * (b / p) + b % p := by rw [hab', ha.2, hb.2]
                  _ = b := Nat.div_add_mod b p
              rw [← Finset.card_image_of_injOn hinj]
              apply card_noCarryIn_le hph n
              · intro z hz
                obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
                exact hdivlt t (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1
              · intro z hz
                obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
                exact hHz t (Finset.mem_filter.1 ht).1
          _ = U.card * (h * (h + 1) ^ n) := smul_eq_mul _ _
      have hUmem : ∀ u ∈ U, h < u ∧ u < p := by
        intro u hu
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
        have := (Finset.mem_filter.1 hc).2
        exact ⟨by omega, hmodlt c⟩
      have hUle : U.card ≤ h + 1 := by
        have := fiber_sum hph ∅ U (by simp) hUmem (by simp)
        simpa using this
      -- low fibers: `|F_s| + |U| ≤ h + 1`
      have hL_card : L.card ≤ S.card * (h + 1 - U.card) := by
        calc L.card = ∑ s ∈ S, (L.filter fun x => x / p = s).card :=
              Finset.card_eq_sum_card_image _ _
          _ ≤ S.card • (h + 1 - U.card) := by
              apply Finset.sum_le_card_nsmul
              intro s _
              have hinj : Set.InjOn (· % p) ((L.filter fun x => x / p = s : Finset ℕ) :
                  Set ℕ) := by
                intro a ha b hb hab
                rw [Finset.mem_coe, Finset.mem_filter] at ha hb
                have hab' : a % p = b % p := hab
                calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
                  _ = p * (b / p) + b % p := by rw [hab', ha.2, hb.2]
                  _ = b := Nat.div_add_mod b p
              rw [← Finset.card_image_of_injOn hinj]
              have hfs := fiber_sum hph ((L.filter fun x => x / p = s).image (· % p)) U
                (by
                  intro x hx
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
                  exact (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2)
                hUmem
                (by
                  intro x hx y hy u hu hcon
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
                  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
                  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
                  obtain ⟨h1, h2⟩ := hcon
                  have h1' : a % p + c % p < p := h1
                  have h2' : p ≤ b % p + c % p := h2
                  rw [Finset.mem_filter, Finset.mem_filter] at ha hb
                  rw [Finset.mem_filter] at hc
                  have hac : a ≠ c := by
                    intro e
                    rw [e] at ha
                    exact hc.2 ha.1.2
                  have hbc : b ≠ c := by
                    intro e
                    rw [e] at hb
                    exact hc.2 hb.1.2
                  have e1 := hcl a ha.1.1 c hc.1 hac
                  have e2 := hcl b hb.1.1 c hc.1 hbc
                  rw [hlow a c h1'] at e1
                  rw [hhigh b c h2'] at e2
                  have hle := carryCount_le_carryCountIn p (n + 2) (a / p) (c / p)
                  rw [ha.2] at e1 hle
                  rw [hb.2] at e2
                  omega)
              omega
          _ = S.card * (h + 1 - U.card) := smul_eq_mul _ _
      have hTc : T.card = L.card + H.card :=
        (Finset.card_filter_add_card_filter_not _).symm
      obtain ⟨q, hq⟩ : ∃ q, q + U.card = h + 1 := ⟨h + 1 - U.card, by omega⟩
      have hq' : h + 1 - U.card = q := by omega
      rw [hq'] at hL_card
      have hSq : S.card * q ≤ h * (h + 1) ^ n * q := Nat.mul_le_mul_right q hS_card
      have hgoal : h * (h + 1) ^ (n + 1) = h * (h + 1) ^ n * q + U.card * (h * (h + 1) ^ n) := by
        rw [pow_succ, ← hq]
        ring
      rw [hgoal]
      omega

/-- **Self-compatible clique bound** (same statement as `zk_self_compatible_clique_bound` in
`Main.lean`; called by `M007.zk_self_compatible_step_high` and by `zk_step_high` in
`Main.lean`). -/
theorem self_compatible_clique_bound (p m : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hm : 1 ≤ m) (T : Finset ℕ) (hT : IsExactOnePascalClique p m T)
    (hself : ∀ t ∈ T, carryCount p (m + 1) t t = 1) :
    T.card ≤ ((p - 1) / 2) * ((p + 1) / 2) ^ (m - 1) := by
  have hph : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨t, ht⟩ := hodd; omega
  have hh1 : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [hh1, show n + 1 - 1 = n by omega]
  exact sc_clique_bound_core hph n T hT.1 (clique_carryCount_eq_one hp hT) hself

end FiberBound
