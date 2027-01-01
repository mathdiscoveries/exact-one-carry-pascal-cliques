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
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace ExactOneCarryPascalClique.Mod.M009
open _root_.ExactOneCarryPascalClique

/-!
# Quotient bound and numeric count for `zk_step_high` (fiber folding)

`zk_step_high` in `Main.lean` uses (S8) `zk_hiQuot_card_le` and (S10) `zk_fold_count`.
`M011` uses (S8), (S9a) `zk_carryIn_zero_left` and (S9b) `zk_carryIn_self_of_bigDigit` for the
equality witness (S9).

The proof of the main theorem does not use (S5a) `zk_lohi_lt`, (S5b) `zk_lohi_ge` and
(S6a) `zk_fiber_sum_strict`.  Its sharpened count comes from `M010.zk_cross_fiber_shrunk`: the
low fiber over `q` and any high fiber together have at most `h` elements when two truncations of
elements with last digit `> h` exist, one equal to `0` and one `q'` with `carriesIn(q, q') ≥ 1`.
That theorem applies the shift identities itself and counts last digits with
`M010.fiber_sum_inner`.

(S8) is proved by last-digit folding: in a pairwise carry-free set the last digits of
distinct elements sum to `< p`, so the classes `{0}, {v, p - v}` (`1 ≤ v ≤ h`) each meet the
set in elements with distinct truncations; induction on the length gives `(h + 1)^n`.  With
carry-in one the last digits of distinct elements sum to `≤ 2h - 1`: at most one has digit
`h`, and the remaining classes `{v, 2h - v}` (`v < h`) give `h (h + 1)^n`, so there are at most
`h (h + 1)^n + 1` elements in all.
-/

namespace FiberFold

open ExactOneCarryPascalClique
open ExactOneCarryPascalClique.Mod.M001.ExactOneCarryPascalClique
  (carryCount clique_carryCount_eq_one)
open ExactOneCarryPascalClique.Mod.M006.FiberBound
  (carryCountIn carryCount_shift_carry carryCountIn_pos carryCountIn_shift)
open ExactOneCarryPascalClique.Mod.M003.DigitShift (carryCount_shift)
open ExactOneCarryPascalClique.Mod.M002.DigitRelax (mod_pow_succ_eq)

/-- (S5a) Low/high pair without a last-digit carry. -/
theorem zk_lohi_lt {p h : ℕ} (hp : p.Prime) (hph : 2 * h + 1 = p) (k : ℕ)
    (A : Finset ℕ) (hA : IsExactOnePascalClique p (k + 1) A) (q q' a c : ℕ)
    (ha : a ∈ (A.filter (fun a => a % p ≤ h)).filter (fun a => a / p = q))
    (hc : c ∈ (A.filter (fun a => ¬ a % p ≤ h)).filter (fun a => a / p = q'))
    (hlt : a % p + c % p < p) :
    carryCount p (k + 1) q q' = 1 := by
  have hp0 : 0 < p := hp.pos
  rw [Finset.mem_filter, Finset.mem_filter] at ha hc
  have hac : a ≠ c := fun e => by subst e; exact hc.1.2 ha.1.2
  have h1 : carryCount p (k + 2) a c = 1 :=
    clique_carryCount_eq_one hp hA a ha.1.1 c hc.1.1 hac
  have hsh := carryCount_shift hp0 k (a / p) (c / p) (a % p) (c % p) hlt
  rw [Nat.div_add_mod, Nat.div_add_mod, ha.2, hc.2] at hsh
  rw [← hsh, h1]

/-- (S5b) Low/high pair with a last-digit carry. -/
theorem zk_lohi_ge {p h : ℕ} (hp : p.Prime) (hph : 2 * h + 1 = p) (k : ℕ)
    (A : Finset ℕ) (hA : IsExactOnePascalClique p (k + 1) A) (q q' a c : ℕ)
    (ha : a ∈ (A.filter (fun a => a % p ≤ h)).filter (fun a => a / p = q))
    (hc : c ∈ (A.filter (fun a => ¬ a % p ≤ h)).filter (fun a => a / p = q'))
    (hge : p ≤ a % p + c % p) :
    carryCountIn p (k + 1) q q' = 0 := by
  have hp0 : 0 < p := hp.pos
  rw [Finset.mem_filter, Finset.mem_filter] at ha hc
  have hac : a ≠ c := fun e => by subst e; exact hc.1.2 ha.1.2
  have h1 : carryCount p (k + 2) a c = 1 :=
    clique_carryCount_eq_one hp hA a ha.1.1 c hc.1.1 hac
  have hsh := carryCount_shift_carry hp0 k (a / p) (c / p) (a % p) (c % p)
    (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hge
  rw [Nat.div_add_mod, Nat.div_add_mod, ha.2, hc.2] at hsh
  omega

/-- (S9a) `0` is carry-in compatible with every `z` whose last digit is below `p - 1`. -/
theorem zk_carryIn_zero_left {p : ℕ} (hp0 : 0 < p) (k z : ℕ) (hz : z % p + 1 < p) :
    carryCountIn p (k + 1) 0 z = 0 := by
  unfold carryCountIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  rw [Nat.zero_mod, zero_add]
  intro hle
  have hlt := Nat.mod_lt z (pow_pos hp0 i)
  have heq : z % p ^ i + 1 = p ^ i := by omega
  have hdvd : p ∣ p ^ i := dvd_pow_self p (by omega)
  have h1 : (z % p ^ i + 1) % p = 0 := by
    rw [heq]
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.mul_mod_right]
  have h2 : (z % p ^ i + 1) % p = (z % p + 1) % p := by
    rw [← Nat.mod_add_mod (z % p ^ i), Nat.mod_mod_of_dvd z hdvd]
  rw [h2, Nat.mod_eq_of_lt hz] at h1
  omega

/-- (S9b) A digit `> h` carries (with carry-in) against itself. -/
theorem zk_carryIn_self_of_bigDigit {p h : ℕ} (hph : 2 * h + 1 = p) (k q : ℕ)
    (hq : ∃ i < k, h < q / p ^ i % p) : 1 ≤ carryCountIn p (k + 1) q q := by
  obtain ⟨i, hik, hd⟩ := hq
  unfold carryCountIn
  apply Finset.card_pos.2
  refine ⟨i + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩⟩
  have hm := mod_pow_succ_eq p q i
  have h1 : p ^ i * (h + 1) ≤ p ^ i * (q / p ^ i % p) := Nat.mul_le_mul_left _ hd
  have h2 : p ^ (i + 1) = p ^ i * (2 * h + 1) := by rw [pow_succ, hph]
  rw [hm, h2]
  generalize q / p ^ i % p = d at h1 ⊢
  generalize q % p ^ i = r
  generalize p ^ i = P at h1 ⊢
  nlinarith [h1]

/-- (S6a) Uniform one-digit interval count with one slot lost at each end. -/
theorem zk_fiber_sum_strict {p h : ℕ} (hph : 2 * h + 1 = p) (F U : Finset ℕ)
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

/-- Arithmetic core of (S10) when `|Qhi| ≤ M`. -/
theorem fold_arith_lt (ST SR G t r L H h M w : ℕ) (h1 : ST + t * w ≤ t * (h + 1))
    (h2 : SR ≤ r) (h3 : t + r = L) (h4 : L ≤ M + 1) (h5 : t ≤ M) (h6 : H ≤ M)
    (h7 : w ≤ h) (h8 : G ≤ H * w) : ST + SR + G ≤ (h + 1) * M + 1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h5
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h7
  have hG : G ≤ (t + a) * w := h8.trans (Nat.mul_le_mul_right w h6)
  nlinarith [Nat.zero_le (a * b)]

/-- Arithmetic core of (S10) when `|Qhi| = M + 1` and `w < h`. -/
theorem fold_arith_full (ST SR G t r L H h M w : ℕ) (h1 : ST + t * w ≤ t * h)
    (h2 : SR ≤ r) (h3 : t + r = L) (h4 : L ≤ M + 1) (h5 : t ≤ M) (h6 : H = M + 1)
    (h7 : w < h) (hhM : h ≤ M) (h8 : G ≤ H * w) : ST + SR + G ≤ (h + 1) * M + 1 := by
  subst h6
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h5
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt h7
  nlinarith [Nat.zero_le (a * b)]

/-- (S10) Numeric fiber count. -/
theorem zk_fold_count (h M w : ℕ) (hwh : w ≤ h) (hhM : h ≤ M)
    (Qlo Qhi : Finset ℕ) (f g : ℕ → ℕ)
    (hg : ∀ q ∈ Qhi, g q ≤ w)
    (hfw : ∀ q ∈ Qlo, f q + w ≤ h + 1)
    (hQlo : Qlo.card ≤ M + 1) (hT : (Qlo.filter (fun q => 2 ≤ f q)).card ≤ M)
    (hQhi : Qhi.card ≤ M + 1)
    (hfull : Qhi.card = M + 1 →
      (∀ q ∈ Qlo.filter (fun q => 2 ≤ f q), f q + w ≤ h) ∧ (w = h → Qlo.card ≤ 1)) :
    ∑ q ∈ Qlo, f q + ∑ q ∈ Qhi, g q ≤ (h + 1) * M + 1 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Qlo (fun q => 2 ≤ f q) f
  have hcard := Finset.card_filter_add_card_filter_not (s := Qlo) (fun q => 2 ≤ f q)
  have hR : ∑ q ∈ Qlo.filter (fun q => ¬ 2 ≤ f q), f q ≤
      (Qlo.filter (fun q => ¬ 2 ≤ f q)).card := by
    have := Finset.sum_le_card_nsmul (Qlo.filter (fun q => ¬ 2 ≤ f q)) f 1
      (fun q hq => by have := (Finset.mem_filter.1 hq).2; omega)
    rw [smul_eq_mul, mul_one] at this
    exact this
  have hG : ∑ q ∈ Qhi, g q ≤ Qhi.card * w := by
    have := Finset.sum_le_card_nsmul Qhi g w hg
    rwa [smul_eq_mul] at this
  rw [← hsplit]
  by_cases hF : Qhi.card = M + 1
  · obtain ⟨hTs, hL1⟩ := hfull hF
    rcases Nat.lt_or_ge w h with hw | hw
    · have hTs2 : ∑ q ∈ Qlo.filter (fun q => 2 ≤ f q), f q +
          (Qlo.filter (fun q => 2 ≤ f q)).card * w ≤
          (Qlo.filter (fun q => 2 ≤ f q)).card * h := by
        have := Finset.sum_le_card_nsmul (Qlo.filter (fun q => 2 ≤ f q)) (fun q => f q + w) h
          hTs
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, smul_eq_mul] at this
        exact this
      exact fold_arith_full _ _ _ _ _ _ _ h M w hTs2 hR hcard hQlo hT hF hw hhM hG
    · have hwe : w = h := by omega
      have hL := hL1 hwe
      have hS : ∑ q ∈ Qlo, f q ≤ Qlo.card := by
        have := Finset.sum_le_card_nsmul Qlo f 1 (fun q hq => by have := hfw q hq; omega)
        rw [smul_eq_mul, mul_one] at this
        exact this
      rw [hsplit]
      rw [hF] at hG
      subst hwe
      nlinarith
  · have hTs1 : ∑ q ∈ Qlo.filter (fun q => 2 ≤ f q), f q +
        (Qlo.filter (fun q => 2 ≤ f q)).card * w ≤
        (Qlo.filter (fun q => 2 ≤ f q)).card * (h + 1) := by
      have := Finset.sum_le_card_nsmul (Qlo.filter (fun q => 2 ≤ f q)) (fun q => f q + w)
        (h + 1) (fun q hq => hfw q (Finset.mem_filter.1 hq).1)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, smul_eq_mul] at this
      exact this
    exact fold_arith_lt _ _ _ _ _ _ _ h M w hTs1 hR hcard hQlo hT (by omega) hwh hG

/-- Folding count: if a last-digit class map `f ∘ (· % p)` into `[0, m)` is injective modulo
the truncation on each class, and each class has at most `B` truncations, then `|W| ≤ m B`. -/
theorem card_le_fold {p : ℕ} (W : Finset ℕ) (f : ℕ → ℕ) (m B : ℕ)
    (hf : ∀ w ∈ W, f (w % p) < m)
    (hinj : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → f (w % p) = f (w' % p) → w / p ≠ w' / p)
    (hB : ∀ c < m, ((W.filter (fun w => f (w % p) = c)).image (· / p)).card ≤ B) :
    W.card ≤ m * B := by
  have hW : W.card = ∑ c ∈ Finset.range m, (W.filter (fun w => f (w % p) = c)).card :=
    Finset.card_eq_sum_card_fiberwise (by intro w hw; exact Finset.mem_range.2 (hf w hw))
  rw [hW]
  have hle : ∀ c ∈ Finset.range m, (W.filter (fun w => f (w % p) = c)).card ≤ B := by
    intro c hc
    rw [← Finset.card_image_of_injOn (f := (· / p))]
    · exact hB c (Finset.mem_range.1 hc)
    · intro a ha b hb hab
      have hab' : a / p = b / p := hab
      obtain ⟨haW, hac⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
      obtain ⟨hbW, hbc⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      by_contra hne
      exact hinj a haW b hbW hne (hac.trans hbc.symm) hab'
  have := Finset.sum_le_card_nsmul (Finset.range m) _ B hle
  rw [Finset.card_range, smul_eq_mul] at this
  exact this

/-- A pairwise carry-free set of numbers `< p^n` has at most `(h + 1)^n` elements. -/
theorem card_pairwise_noCarry_le {p h : ℕ} (hph : 2 * h + 1 = p) :
    ∀ n (W : Finset ℕ), (∀ w ∈ W, w < p ^ n) →
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → carryCount p (n + 1) w w' = 0) →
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
      have hpair : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → w % p + w' % p < p := by
        intro w hw w' hw' hne
        by_contra hge
        have hs : carryCount p (n + 1 + 1) w w' =
            carryCountIn p (n + 1) (w / p) (w' / p) + 1 := by
          have := carryCount_shift_carry hp0 n (w / p) (w' / p) (w % p) (w' % p)
            (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (by omega)
          rw [Nat.div_add_mod, Nat.div_add_mod] at this
          exact this
        have := hW w hw w' hw' hne
        omega
      have hcard := card_le_fold (p := p) W (fun u => min u (p - u)) (h + 1) ((h + 1) ^ n)
        (by
          intro w _
          have := Nat.mod_lt w hp0
          show min (w % p) (p - w % p) < h + 1
          omega)
        (by
          intro w hw w' hw' hne hfe hq
          have hfe' : min (w % p) (p - w % p) = min (w' % p) (p - w' % p) := hfe
          have hlt2 := hpair w hw w' hw' hne
          have hmod : w % p ≠ w' % p := fun e => hne (by
            rw [← Nat.div_add_mod w p, ← Nat.div_add_mod w' p, hq, e])
          omega)
        (by
          intro c _
          apply ih
          · intro v hv
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
            have := hlt w (Finset.mem_filter.1 hw).1
            rw [pow_succ'] at this
            exact Nat.div_lt_of_lt_mul this
          · intro v hv v' hv' hne
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
            obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hv'
            have hww : w ≠ w' := fun e => hne (by rw [e])
            have hwW := (Finset.mem_filter.1 hw).1
            have hwW' := (Finset.mem_filter.1 hw').1
            have hs := carryCount_shift hp0 n (w / p) (w' / p) (w % p) (w' % p)
              (hpair w hwW w' hwW' hww)
            rw [Nat.div_add_mod, Nat.div_add_mod] at hs
            rw [← hs]
            exact hW w hwW w' hwW' hww)
      rw [pow_succ']
      exact hcard

/-- (S8) core: a pairwise carry-in-free set of numbers `< p^(n+1)` has at most
`h (h + 1)^n + 1` elements. -/
theorem card_pairwise_noCarryIn_le {p h : ℕ} (hph : 2 * h + 1 = p) (n : ℕ)
    (Z : Finset ℕ) (hlt : ∀ z ∈ Z, z < p ^ (n + 1))
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → carryCountIn p (n + 2) z z' = 0) :
    Z.card ≤ h * (h + 1) ^ n + 1 := by
  have hp0 : 0 < p := by omega
  have hpair : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → z % p + z' % p + 1 < p := by
    intro z hz z' hz' hne
    by_contra hge
    have hpos : 0 < carryCountIn p (n + 2) z z' := by
      have := carryCountIn_pos n (z / p) (z' / p) (z % p) (z' % p)
        (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (by omega)
      rw [Nat.div_add_mod, Nat.div_add_mod] at this
      exact this
    have := hZ z hz z' hz' hne
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Z) (fun z => z % p = h)
  have hmid : (Z.filter (fun z => z % p = h)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    by_contra hne
    have := hpair a ha.1 b hb.1 hne
    omega
  have hrest := card_le_fold (p := p) (Z.filter (fun z => ¬ z % p = h))
    (fun u => min u (2 * h - u)) h ((h + 1) ^ n)
    (by
      intro z hz
      have := Nat.mod_lt z hp0
      have hzh := (Finset.mem_filter.1 hz).2
      show min (z % p) (2 * h - z % p) < h
      omega)
    (by
      intro z hz z' hz' hne hfe hq
      have hfe' : min (z % p) (2 * h - z % p) = min (z' % p) (2 * h - z' % p) := hfe
      have hlt2 := hpair z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1 hne
      have hmod : z % p ≠ z' % p := fun e => hne (by
        rw [← Nat.div_add_mod z p, ← Nat.div_add_mod z' p, hq, e])
      omega)
    (by
      intro c _
      apply card_pairwise_noCarry_le hph n
      · intro v hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
        have := hlt z (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1
        rw [pow_succ'] at this
        exact Nat.div_lt_of_lt_mul this
      · intro v hv v' hv' hne
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hv'
        have hzz : z ≠ z' := fun e => hne (by rw [e])
        have hzZ := (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1
        have hzZ' := (Finset.mem_filter.1 (Finset.mem_filter.1 hz').1).1
        have hs := carryCountIn_shift hp0 n (z / p) (z' / p) (z % p) (z' % p)
          (hpair z hzZ z' hzZ' hzz)
        rw [Nat.div_add_mod, Nat.div_add_mod] at hs
        rw [← hs]
        exact hZ z hzZ z' hzZ' hzz)
  omega

/-- (S8) Digit folding: a pairwise `carriesIn = 0` set has at most `M + 1` elements. -/
theorem zk_hiQuot_card_le {p h : ℕ} (hph : 2 * h + 1 = p) (k : ℕ) (hk : 1 ≤ k)
    (Z : Finset ℕ) (hlt : ∀ z ∈ Z, z < p ^ k)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → carryCountIn p (k + 1) z z' = 0) :
    Z.card ≤ h * (h + 1) ^ (k - 1) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact card_pairwise_noCarryIn_le hph n Z hlt hZ

end FiberFold
