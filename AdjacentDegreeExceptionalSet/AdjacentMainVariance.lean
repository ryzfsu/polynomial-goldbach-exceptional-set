/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.ExceptionalSqrtTarget
public import AdjacentDegreeExceptionalSet.AdjacentVarianceTransfer
public import AdjacentDegreeExceptionalSet.PrincipalFourierTerm
public import AdjacentDegreeExceptionalSet.AdjacentLowerEnergy
public import AdjacentDegreeExceptionalSet.AdjacentUpperMass
public import AdjacentDegreeExceptionalSet.AdjacentConvolutionCount

@[expose] public section

open scoped BigOperators
open Polynomial
open AdjacentDegreeExceptionalSet.Ternary AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section
open Classical

private theorem adjacentTarget_injOn (n : ℕ) :
    Set.InjOn (adjacentTarget n) ↑(monics (ZMod 3) n) := by
  intro F hF G hG h
  obtain ⟨hFm, hFd⟩ := ArithmeticEuler.mem_monics_iff.mp (show F ∈ monics (ZMod 3) n from hF)
  obtain ⟨hGm, hGd⟩ := ArithmeticEuler.mem_monics_iff.mp (show G ∈ monics (ZMod 3) n from hG)
  ext i
  rcases lt_trichotomy i n with hi | heq | hi
  · have he := congrFun h (⟨i, hi⟩ : Fin n)
    simp only [adjacentTarget, coeff_sub] at he
    linear_combination he
  · rw [heq]
    calc
      F.coeff n = 1 := by simpa only [hFd] using hFm.coeff_natDegree
      _ = G.coeff n := by simpa only [hGd] using hGm.coeff_natDegree.symm
  · have hf : F.natDegree < i := by simpa only [hFd] using hi
    have hg : G.natDegree < i := by simpa only [hGd] using hi
    rw [coeff_eq_zero_of_natDegree_lt hf, coeff_eq_zero_of_natDegree_lt hg]

private theorem adjacentVectors_card (n : ℕ) :
    (Fintype.card (AdjacentVectors n) : ℝ) = 3 ^ n := by
  simp [AdjacentVectors, Fintype.card_fun, ZMod.card]

/-- The two physical Fourier estimates needed for variance transfer. -/
structure AdjacentPhysicalFourierErrors {n : ℕ} (s : AdjacentPrincipalSpectrum n) : Prop where
  upper_error : ∀ χ, ‖classFourier (adjacentUpperWeight n) χ - s.upper χ‖ ^ 2 ≤
    (n : ℝ) ^ 2 * ((3 : ℝ)^n) ^ 2 / 3 ^ adjacentCutoff n
  lower_error : ∀ χ, ‖classFourier (adjacentLowerWeight n) χ - s.lower χ‖ ^ 2 ≤
    ((n - 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ)^(n - 1)) ^ 2 / 3 ^ adjacentCutoff n

theorem adjacent_step3_bessel_transfer {n : ℕ} (hn : 180 ≤ n)
    (s : AdjacentPrincipalSpectrum n) (h : AdjacentPhysicalFourierErrors s) :
    (∑ F ∈ monics (ZMod 3) n,
      (weightedPrimeCount n F - adjacentInverseMain n s.upper s.lower (adjacentTarget n F))^2) ≤
      4 * (n : ℝ)^3 * ((3 : ℝ)^n)^2 * Real.sqrt ((3 : ℝ)^n) := by
  exact adjacent_variance_transfer n hn (adjacentTarget n) (adjacentTarget_injOn n)
    (adjacentUpperWeight n) (adjacentLowerWeight n) (adjacentInverseMain n s.upper s.lower)
    s.upper s.lower (adjacentVectors_card n) h.upper_error h.lower_error (adjacent_step3_upper_mass s) (adjacentLowerWeight_energy hn)
    (adjacent_step2_main_fourier hn s) (conv_eq_wpc (by omega))

theorem mainVariance_of_principal_fourier_errors
    (principal : ∀ n, 180 ≤ n → Nonempty (AdjacentPrincipalSpectrum n))
    (physicalErrors : ∀ n, 180 ≤ n → ∀ s : AdjacentPrincipalSpectrum n,
      AdjacentPhysicalFourierErrors s) : ExceptionalMainVariance := by
  intro n hn
  obtain ⟨s⟩ := principal n hn
  refine ⟨fun F => adjacentInverseMain n s.upper s.lower (adjacentTarget n F), ?_,
    adjacent_step3_bessel_transfer hn s (physicalErrors n hn s)⟩
  intro F hF
  obtain ⟨heq, hseries⟩ := adjacent_step2_inverse_series hn s F hF
  change (3 : ℝ)^n / 24 ≤ adjacentInverseMain n s.upper s.lower (adjacentTarget n F)
  rw [heq]
  have hpow : (3 : ℝ)^n = (3 : ℝ)^(n - 1) * 3 := by
    calc
      (3 : ℝ)^n = (3 : ℝ)^((n - 1) + 1) := congrArg (fun m : ℕ => (3 : ℝ)^m) (by omega)
      _ = _ := pow_succ _ _
  rw [hpow]
  calc
    (3 : ℝ)^(n - 1) * 3 / 24 = (3 : ℝ)^(n - 1) * (1 / 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hseries (by positivity)

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_step3_bessel_transfer
#print axioms AdjacentDegreeExceptionalSet.Exceptional.mainVariance_of_principal_fourier_errors
