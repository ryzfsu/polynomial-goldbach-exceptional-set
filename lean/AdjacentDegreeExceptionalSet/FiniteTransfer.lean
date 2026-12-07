/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.PrimeExceptional
public import AdjacentDegreeExceptionalSet.FiniteConvolution
public import AdjacentDegreeExceptionalSet.FiniteBessel
public import AdjacentDegreeExceptionalSet.BesselBudget

@[expose] public section

open scoped BigOperators
open AdjacentDegreeExceptionalSet.Ternary

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem convolution_bessel {G : Type*} [AddCommGroup G] [Fintype G]
    (targets : Finset G) (a b main : G → ℝ)
    (mainA mainB : AddChar G ℂ → ℂ)
    (deltaA deltaB massA massB budget : ℝ)
    (ha : ∀ χ, ‖classFourier a χ - mainA χ‖^2 ≤ deltaA)
    (hb : ∀ χ, ‖classFourier b χ - mainB χ‖^2 ≤ deltaB)
    (hda : 0 ≤ deltaA) (hdb : 0 ≤ deltaB)
    (hma : ∑ χ, ‖mainA χ‖^2 ≤ massA)
    (hmb : ∑ χ, ‖classFourier b χ‖^2 ≤ massB)
    (hmain : ∀ χ, classFourier main χ = mainA χ * mainB χ)
    (hbudget : 2 * (deltaA * massB + deltaB * massA) ≤
      (Fintype.card G : ℝ) * budget) :
    (∑ x ∈ targets, (additiveConvolution a b x - main x)^2) ≤ budget := by
  classical
  apply finite_real_bessel targets (fun x => additiveConvolution a b x - main x)
  have hfourier (χ : AddChar G ℂ) :
      classFourier (fun x => additiveConvolution a b x - main x) χ =
        classFourier a χ * classFourier b χ - mainA χ * mainB χ := by
    rw [← fourier_convolution, ← hmain]
    simp only [classFourier, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  simp_rw [hfourier]
  exact (product_square_error Finset.univ (classFourier a) (classFourier b) mainA mainB
    deltaA deltaB massA massB (fun χ _ => ha χ) (fun χ _ => hb χ) hda hdb hma hmb).trans hbudget

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.convolution_bessel
