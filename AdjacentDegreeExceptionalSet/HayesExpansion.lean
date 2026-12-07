/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

def phaseCoefficient (phase : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (∑ x : G, phase x * conj (χ x)) / (Fintype.card G : ℂ)

theorem phase_expansion (phase : G → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, phaseCoefficient phase χ * χ x = phase x := by
  classical
  have hn : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : G)⟩).ne'
  unfold phaseCoefficient
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have horth (y : G) :
      (∑ χ : AddChar G ℂ, phase y * conj (χ y) * χ x) =
        if x = y then phase y * (Fintype.card G : ℂ) else 0 := by
    calc
      _ = phase y * ∑ χ : AddChar G ℂ, χ (x - y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        rw [← AddChar.inv_apply_eq_conj, sub_eq_add_neg, χ.map_add_eq_mul,
          AddChar.map_neg_eq_inv]
        ring
      _ = _ := by simp [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite]
  simp_rw [horth]
  simpa [eq_comm, hn]

theorem hayes_expansion_error {T : Type*} (terms : Finset T)
    (weight : T → ℂ) (coordinate : T → G) (phase : G → ℂ)
    (centre : ℂ) (delta l1 : ℝ)
    (hnorm : (∑ χ : AddChar G ℂ, ‖phaseCoefficient phase χ‖) ≤ l1)
    (hdelta : 0 ≤ delta)
    (hcharacter : ∀ χ : AddChar G ℂ,
      ‖(∑ z ∈ terms, weight z * χ (coordinate z)) -
        (if χ = 1 then centre else 0)‖ ≤ delta) :
    ‖(∑ z ∈ terms, weight z * phase (coordinate z)) -
      phaseCoefficient phase 1 * centre‖ ≤ l1 * delta := by
  classical
  have hsignal :
      (∑ z ∈ terms, weight z * phase (coordinate z)) =
        ∑ χ : AddChar G ℂ, phaseCoefficient phase χ *
          (∑ z ∈ terms, weight z * χ (coordinate z)) := by
    simp_rw [← phase_expansion phase (coordinate _), Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hcentre :
      phaseCoefficient phase 1 * centre =
        ∑ χ : AddChar G ℂ, phaseCoefficient phase χ * (if χ = 1 then centre else 0) := by
    simp [mul_ite]
  rw [hsignal, hcentre, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ χ : AddChar G ℂ, ‖phaseCoefficient phase χ‖ * delta := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hcharacter χ) (norm_nonneg _)
    _ = _ * delta := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hnorm hdelta

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.phase_expansion
#print axioms AdjacentDegreeExceptionalSet.Exceptional.hayes_expansion_error
