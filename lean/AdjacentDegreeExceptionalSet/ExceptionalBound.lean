/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.ExceptionalCount
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem ternary_zero_count_of_bessel {ι : Type*} [DecidableEq ι]
    (targets : Finset ι) (count main : ι → ℝ) (n N : ℕ) (H : ℝ)
    (hn : 2 ≤ n) (hcard : (targets.card : ℝ) ≤ 3 ^ n)
    (hmain : N ≤ n → ∀ i ∈ targets, (3 : ℝ)^n / 60 ≤ main i)
    (hbudget : N ≤ n → (∑ i ∈ targets, (count i - main i)^2) ≤
      75 * H^2 * (n : ℝ)^3 * ((3 : ℝ)^n)^2 * Real.sqrt ((3 : ℝ)^n)) :
    ((targets.filter fun i => count i = 0).card : ℝ) ≤
      min (3 ^ n) (max (Real.sqrt ((3 : ℝ)^N)) (270000 * H^2) *
        (n : ℝ)^3 * Real.sqrt ((3 : ℝ)^n)) := by
  have hfilter : ((targets.filter fun i => count i = 0).card : ℝ) ≤ 3 ^ n :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hcard
  have hpow : (0 : ℝ) < 3 ^ n := pow_pos (by norm_num) _
  have hsqrt : 0 ≤ Real.sqrt ((3 : ℝ)^n) := Real.sqrt_nonneg _
  have hcube : (1 : ℝ) ≤ (n : ℝ)^3 := by
    have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact one_le_pow₀ h
  apply le_min hfilter
  by_cases hN : N ≤ n
  · have h := zero_count_mul_sq_le targets count main ((3 : ℝ)^n / 60)
      (75 * H^2 * (n : ℝ)^3 * ((3 : ℝ)^n)^2 * Real.sqrt ((3 : ℝ)^n))
      (by positivity) (hmain hN) (hbudget hN)
    have h' : ((targets.filter fun i => count i = 0).card : ℝ) *
        ((3 : ℝ)^n)^2 ≤
        (270000 * H^2 * (n : ℝ)^3 * Real.sqrt ((3 : ℝ)^n)) * ((3 : ℝ)^n)^2 := by
      nlinarith only [h]
    exact ((mul_le_mul_iff_right₀ (pow_pos hpow 2)).mp (by simpa only [mul_comm] using h')).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hsqrt)
  · have hp : (3 : ℝ)^n ≤ 3^N := pow_le_pow_right₀ (by norm_num) (by omega)
    have hs := Real.sqrt_le_sqrt hp
    calc
      _ ≤ (3 : ℝ)^n := hfilter
      _ = Real.sqrt ((3 : ℝ)^n) * Real.sqrt ((3 : ℝ)^n) :=
        (Real.mul_self_sqrt hpow.le).symm
      _ ≤ Real.sqrt ((3 : ℝ)^N) * Real.sqrt ((3 : ℝ)^n) :=
        mul_le_mul_of_nonneg_right hs hsqrt
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hsqrt
        exact (le_max_left _ _).trans (le_mul_of_one_le_right
          (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) hcube)

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.ternary_zero_count_of_bessel
