/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.PhaseParseval

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem phase_l1_le_sqrt_card (phase : G → ℂ) (hp : ∀ x, ‖phase x‖ = 1) :
    (∑ χ : AddChar G ℂ, ‖phaseCoefficient phase χ‖) ≤ Real.sqrt (Fintype.card G) := by
  classical
  have hc : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : G)⟩)
  have henergy : (∑ χ : AddChar G ℂ, ‖phaseCoefficient phase χ‖ ^ 2) = 1 := by
    apply (mul_right_cancel₀ hc.ne')
    simpa [hp] using phase_parseval phase
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (AddChar G ℂ))
    (fun χ => ‖phaseCoefficient phase χ‖) (fun _ => (1 : ℝ))
  have hcard : (Fintype.card (AddChar G ℂ) : ℝ) ≤ Fintype.card G := by
    exact_mod_cast (AddChar.card_addChar_le G ℂ)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    henergy, one_mul] at h
  have h := h.trans hcard
  have hr := Real.sq_sqrt hc.le
  nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (AddChar G ℂ)))
    (fun χ _ => norm_nonneg (phaseCoefficient phase χ)), Real.sqrt_nonneg (Fintype.card G)]

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.phase_l1_le_sqrt_card
