/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.HayesExpansion

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace AdjacentDegreeExceptionalSet.Exceptional

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem phase_parseval (phase : G → ℂ) :
    (∑ χ : AddChar G ℂ, ‖phaseCoefficient phase χ‖ ^ 2) *
      (Fintype.card G : ℝ) = ∑ x : G, ‖phase x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm]
  rw [Finset.sum_mul]
  calc
    _ = ∑ χ : AddChar G ℂ,
        phaseCoefficient phase χ * (∑ x : G, conj (phase x) * χ x) := by
      apply Finset.sum_congr rfl
      intro χ _
      unfold phaseCoefficient
      rw [map_div₀ (starRingEnd ℂ), map_sum (starRingEnd ℂ)]
      simp only [map_mul, Complex.conj_conj]
      have hn : (Fintype.card G : ℂ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : G)⟩).ne'
      simp only [map_natCast]
      field_simp
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = conj (phase x) * ∑ χ : AddChar G ℂ, phaseCoefficient phase χ * χ x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ _
          ring
        _ = _ := by rw [phase_expansion, mul_comm]

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.phase_parseval
