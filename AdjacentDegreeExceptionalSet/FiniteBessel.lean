/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.Core.CenteredParseval
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open AdjacentDegreeExceptionalSet.Ternary

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem finite_real_bessel {G : Type*} [AddCommGroup G] [Fintype G]
    (targets : Finset G) (error : G → ℝ) (budget : ℝ)
    (hbudget : (∑ χ : AddChar G ℂ, ‖classFourier error χ‖^2) ≤
      (Fintype.card G : ℝ) * budget) :
    (∑ x ∈ targets, error x ^ 2) ≤ budget := by
  classical
  have hn : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨0⟩)
  rw [class_parseval] at hbudget
  have htotal := (mul_le_mul_iff_right₀ hn).mp hbudget
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ targets) (fun x _ _ => sq_nonneg (error x))).trans htotal

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.finite_real_bessel
