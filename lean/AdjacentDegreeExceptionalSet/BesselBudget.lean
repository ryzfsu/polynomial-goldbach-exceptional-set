/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- Control the squared error of a product from pointwise errors of its factors. -/
theorem product_square_error {ι : Type*}
    (frequencies : Finset ι) (a b mainA mainB : ι → ℂ)
    (deltaA deltaB massA massB : ℝ)
    (ha : ∀ i ∈ frequencies, ‖a i - mainA i‖^2 ≤ deltaA)
    (hb : ∀ i ∈ frequencies, ‖b i - mainB i‖^2 ≤ deltaB)
    (hdeltaA : 0 ≤ deltaA) (hdeltaB : 0 ≤ deltaB)
    (hmassA : ∑ i ∈ frequencies, ‖mainA i‖^2 ≤ massA)
    (hmassB : ∑ i ∈ frequencies, ‖b i‖^2 ≤ massB) :
    ∑ i ∈ frequencies, ‖a i * b i - mainA i * mainB i‖^2 ≤
      2 * (deltaA * massB + deltaB * massA) := by
  calc
    _ ≤ ∑ i ∈ frequencies, 2 * (deltaA * ‖b i‖^2 + deltaB * ‖mainA i‖^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have he : a i * b i - mainA i * mainB i =
          (a i - mainA i) * b i + mainA i * (b i - mainB i) := by ring
      have h := norm_add_le ((a i - mainA i) * b i) (mainA i * (b i - mainB i))
      rw [norm_mul, norm_mul] at h
      have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [← he] at hs
      have h1 := mul_le_mul_of_nonneg_right (ha i hi) (sq_nonneg ‖b i‖)
      have h2 := mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg ‖mainA i‖)
      nlinarith only [hs, h1, h2,
        sq_nonneg (‖a i - mainA i‖ * ‖b i‖ - ‖mainA i‖ * ‖b i - mainB i‖)]
    _ = 2 * (deltaA * (∑ i ∈ frequencies, ‖b i‖^2) +
        deltaB * (∑ i ∈ frequencies, ‖mainA i‖^2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
      gcongr

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.product_square_error
