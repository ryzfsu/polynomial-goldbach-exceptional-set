/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- Counting zero fibers from a lower bound on the approximating main term. -/
theorem zero_count_mul_sq_le {ι : Type*} [DecidableEq ι]
    (targets : Finset ι) (count main : ι → ℝ) (margin budget : ℝ)
    (hmargin : 0 ≤ margin) (hmain : ∀ i ∈ targets, margin ≤ main i)
    (hbudget : (∑ i ∈ targets, (count i - main i)^2) ≤ budget) :
    ((targets.filter fun i => count i = 0).card : ℝ) * margin^2 ≤ budget := by
  calc
    _ = ∑ _i ∈ targets.filter (fun i => count i = 0), margin^2 := by simp
    _ ≤ ∑ i ∈ targets.filter (fun i => count i = 0), (count i - main i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hit, hiz⟩ := Finset.mem_filter.mp hi
      rw [hiz]
      have h := hmain i hit
      have hnonneg : 0 ≤ main i := hmargin.trans h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hnonneg hmargin)]
    _ ≤ ∑ i ∈ targets, (count i - main i)^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro i _ _
        exact sq_nonneg _
    _ ≤ budget := hbudget

theorem zero_count_le {ι : Type*} [DecidableEq ι]
    (targets : Finset ι) (count main : ι → ℝ) (margin budget : ℝ)
    (hmargin : 0 < margin) (hmain : ∀ i ∈ targets, margin ≤ main i)
    (hbudget : (∑ i ∈ targets, (count i - main i)^2) ≤ budget) :
    ((targets.filter fun i => count i = 0).card : ℝ) ≤ budget / margin^2 := by
  exact (le_div_iff₀ (pow_pos hmargin _)).mpr
    (zero_count_mul_sq_le targets count main margin budget hmargin.le hmain hbudget)

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.zero_count_le
