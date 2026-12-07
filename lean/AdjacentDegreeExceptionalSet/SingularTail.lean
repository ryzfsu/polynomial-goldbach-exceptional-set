/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.EulerProduct

theorem prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv₀ : ∀ i ∈ s, 0 ≤ v i) (hv₁ : ∀ i ∈ s, v i ≤ 1) :
    1 - ∑ i ∈ s, v i ≤ ∏ i ∈ s, (1 - v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have h0 := hv₀ i (Finset.mem_insert_self _ _)
      have h1 := hv₁ i (Finset.mem_insert_self _ _)
      have hs : 0 ≤ ∑ j ∈ s, v j :=
        Finset.sum_nonneg (fun j hj => hv₀ j (Finset.mem_insert_of_mem hj))
      have hp := ih
        (fun j hj => hv₀ j (Finset.mem_insert_of_mem hj))
        (fun j hj => hv₁ j (Finset.mem_insert_of_mem hj))
      calc
        1 - (v i + ∑ j ∈ s, v j) ≤ (1 - v i) * (1 - ∑ j ∈ s, v j) := by
          nlinarith [mul_nonneg h0 hs]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h1)

theorem finiteEulerLower {ι : Type*} (s₁ s₂ : Finset ι) (a v : ι → ℝ)
    (hcard : s₁.card ≤ 3) (hsum : ∑ i ∈ s₂, v i ≤ 3 / 8)
    (hv₀ : ∀ i ∈ s₂, 0 ≤ v i) (hv₁ : ∀ i ∈ s₂, v i ≤ 1)
    (ha₁ : ∀ i ∈ s₁, (3 : ℝ) / 4 ≤ 1 + a i)
    (ha₂ : ∀ i ∈ s₂, 1 - v i ≤ 1 + a i) :
    (1 : ℝ) / 4 ≤ (∏ i ∈ s₁, (1 + a i)) * (∏ i ∈ s₂, (1 + a i)) := by
  have h1 : (27 : ℝ) / 64 ≤ ∏ i ∈ s₁, (1 + a i) := calc
    (27 : ℝ) / 64 = ((3 : ℝ) / 4)^3 := by norm_num
    _ ≤ ((3 : ℝ) / 4)^s₁.card := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    _ = ∏ _i ∈ s₁, ((3 : ℝ) / 4) := by simp only [Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod₀ (by intro i hi; norm_num) ha₁
  have h2 : (5 : ℝ) / 8 ≤ ∏ i ∈ s₂, (1 + a i) := calc
    (5 : ℝ) / 8 ≤ 1 - ∑ i ∈ s₂, v i := by linarith
    _ ≤ ∏ i ∈ s₂, (1 - v i) := prod_one_sub_ge_one_sub_sum s₂ v hv₀ hv₁
    _ ≤ _ := Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr (hv₁ i hi)) ha₂
  calc
    (1 : ℝ) / 4 ≤ (27 / 64) * (5 / 8) := by norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by linarith)

theorem tiltedEulerBound {ι : Type*} (s : Finset ι) (b : ι → ℝ) (C : ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hbudget : ∑ i ∈ s, b i ≤ C) :
    ∏ i ∈ s, (1 + b i) ≤ Real.exp C := by
  calc
    ∏ i ∈ s, (1 + b i) ≤ ∏ i ∈ s, Real.exp (b i) :=
      Finset.prod_le_prod₀
        (fun i hi => by linarith [hb i hi])
        (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (b i))
    _ = Real.exp (∑ i ∈ s, b i) := by rw [Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr hbudget

theorem explicitTail (n B : ℕ) (hB : n ≤ 2 * B + 2) (hn : 180 ≤ n) :
    Real.exp (26 + (n : ℝ) / 12) / (2 : ℝ)^B ≤ 1 / 8 := by
  have hn' : (180 : ℝ) ≤ n := by exact_mod_cast hn
  have hB' : (n : ℝ) ≤ 2 * (B : ℝ) + 2 := by exact_mod_cast hB
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_inv] at hl
    linarith
  have hpow : Real.exp ((B : ℝ) / 2) ≤ (2 : ℝ)^B := by
    rw [show (B : ℝ) / 2 = (B : ℝ) * (1 / 2) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hhalf _
  have hpow3 : 8 ≤ Real.exp 3 := by
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      (8 : ℝ) = 2^3 := by norm_num
      _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  apply (div_le_iff₀ (by positivity)).2
  calc
    Real.exp (26 + (n : ℝ) / 12) ≤ Real.exp ((B : ℝ) / 2 - 3) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp ((B : ℝ) / 2) / Real.exp 3 := by rw [Real.exp_sub]
    _ ≤ (2 : ℝ)^B / 8 := by
      calc
        Real.exp ((B : ℝ) / 2) / Real.exp 3 ≤ (2 : ℝ)^B / Real.exp 3 :=
          div_le_div_of_nonneg_right hpow (Real.exp_pos 3).le
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow3
    _ = 1 / 8 * (2 : ℝ)^B := by ring

theorem truncatedSeriesLower (n B : ℕ) (full trunc tilt : ℝ)
    (hB : n ≤ 2 * B + 2) (hn : 180 ≤ n)
    (hfull : 1 / 4 ≤ full)
    (htilt : tilt ≤ Real.exp (26 + (n : ℝ) / 12))
    (htail : |full - trunc| ≤ tilt / (2 : ℝ)^B) :
    1 / 8 ≤ trunc := by
  have hh := calc
    full - trunc ≤ |full - trunc| := le_abs_self _
    _ ≤ tilt / (2 : ℝ)^B := htail
    _ ≤ Real.exp (26 + (n : ℝ) / 12) / (2 : ℝ)^B :=
      div_le_div_of_nonneg_right htilt (by positivity)
    _ ≤ 1 / 8 := explicitTail n B hB hn
  linarith

open Classical in
theorem finiteDegreeTail {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (d : ι → ℕ) (B : ℕ) :
    |(∏ i ∈ s, (1 + a i)) -
      ∑ t ∈ s.powerset.filter (fun t => (∑ i ∈ t, d i) ≤ B), ∏ i ∈ t, a i| ≤
      (∏ i ∈ s, (1 + |a i| * (2 : ℝ)^(d i))) / (2 : ℝ)^B := by
  let deg (t : Finset ι) := ∑ i ∈ t, d i
  let coeff (t : Finset ι) := ∏ i ∈ t, a i
  let low := s.powerset.filter (fun t => deg t ≤ B)
  let high := s.powerset.filter (fun t => ¬ deg t ≤ B)
  have hpart : (∑ t ∈ low, coeff t) + ∑ t ∈ high, coeff t =
      ∑ t ∈ s.powerset, coeff t :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change |(∏ i ∈ s, (1 + a i)) - ∑ t ∈ low, coeff t| ≤ _
  have heq : (∏ i ∈ s, (1 + a i)) = (∑ t ∈ low, coeff t) +
      ∑ t ∈ high, coeff t := (Finset.prod_one_add s).trans hpart.symm
  rw [heq, add_sub_cancel_left]
  apply (le_div_iff₀ (by positivity)).2
  rw [Finset.prod_one_add]
  calc
    (|∑ t ∈ high, coeff t| * (2 : ℝ)^B) ≤
        (∑ t ∈ high, |coeff t|) * (2 : ℝ)^B :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs coeff high) (by positivity)
    _ = ∑ t ∈ high, |coeff t| * (2 : ℝ)^B := Finset.sum_mul ..
    _ ≤ ∑ t ∈ high, ∏ i ∈ t, (|a i| * (2 : ℝ)^(d i)) := by
      apply Finset.sum_le_sum
      intro t ht
      have ht' : B ≤ deg t :=
        Nat.le_of_lt (Nat.lt_of_not_ge ((Finset.mem_filter.mp ht).2))
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      change |coeff t| * (2 : ℝ)^B ≤ (∏ i ∈ t, |a i|) * (2 : ℝ)^(deg t)
      have habs : |coeff t| = ∏ i ∈ t, |a i| := by
        change |∏ i ∈ t, a i| = _
        exact Finset.abs_prod t a
      rw [← habs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) ht') (abs_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun t _ _ => Finset.prod_nonneg (by intros; positivity))

#print axioms finiteEulerLower
#print axioms tiltedEulerBound
#print axioms truncatedSeriesLower
#print axioms finiteDegreeTail

end AdjacentDegreeExceptionalSet.EulerProduct
