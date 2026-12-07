/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentUniformBallErrorLe

@[expose] public section

open scoped BigOperators
open Polynomial
open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section

private theorem weighted_ball_prime_error_sq_le (weil : WeilHayesF3Le)
    {G : TernaryPoly} (hG : G.Monic) (A D S : TernaryPoly)
    {ell m B : ℕ} (psi : AddChar (ZMod 3) ℂ)
    (hB : 2 ≤ B) (hwidth : G.natDegree + ell + B = m)
    [Fintype (BoxClass (ZMod 3) G ell)]
    (hphase : ∀ P ∈ primes (ZMod 3) m, ∀ (hP : P.Monic)
        (u : (Residue (ZMod 3) G)ˣ), u.val = modResidue (ZMod 3) G P →
      ballBoxPhase hG A D ell psi (Additive.ofMul (u, topClass (ZMod 3) ell P hP)) =
        psi ((S * P.reverse).coeff (m + 1))) :
    ‖(m : ℂ) * (∑ P ∈ primes (ZMod 3) m, psi ((S * P.reverse).coeff (m + 1))) -
        phaseCoefficient (ballBoxPhase hG A D ell psi) 1 * (3 : ℂ)^m‖ ^ 2 ≤
      (3 : ℝ) ^ (m - B) * ((m : ℝ)^2 * (3 : ℝ)^m) := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (weighted_ball_prime_error_le weil hG A D S psi hB hwidth hphase) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul,
    Nat.mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num)] at h
  apply h.trans
  have hc := adjacent_box_card_le hG ell
  rw [show m - B = G.natDegree + ell by omega]
  gcongr
  exact_mod_cast hc

/-- The uniform estimate for the specific jet used to define the principal term. -/
theorem adjacent_specified_ball_error_le (weil : WeilHayesF3Le)
    (S U V C D : TernaryPoly) {B m : ℕ} (hB : 2 ≤ B) (hm : 2 * B ≤ m)
    (hc : BallCenter B S U V) (psi : AddChar (ZMod 3) ℂ)
    (hC : X ^ (m + 2) ∣ V * C - U)
    (hS : S = C + X ^ (B + max U.natDegree V.natDegree + 1) * D)
    (hG : (V.reflect (max U.natDegree V.natDegree)).Monic) :
    let d := max U.natDegree V.natDegree
    let ell := m - (B + d)
    letI := adjacentBoxFintype hG ell
    ‖(m : ℂ) * (∑ P ∈ primes (ZMod 3) m, psi ((S * P.reverse).coeff (m + 1))) -
        phaseCoefficient (ballBoxPhase hG (U.reflect d) D ell psi) 1 * (3 : ℂ)^m‖ ^ 2 ≤
      (3 : ℝ) ^ (m - B) * ((m : ℝ)^2 * (3 : ℝ)^m) := by
  let d := max U.natDegree V.natDegree
  let k := B + d + 1
  let ell := m - (B + d)
  change d ≤ B ∧ _ at hc
  obtain ⟨hdB, hV, hU, _, _⟩ := hc
  have hdV : V.natDegree ≤ d := le_max_right _ _
  have hdU : U.natDegree ≤ d := le_max_left _ _
  have hGdeg := (reflect_center_denominator V d hV hdV).2
  have hw : k + ell = m + 1 := by dsimp [k, ell]; omega
  have hwidth : (V.reflect d).natDegree + ell + B = m := by rw [hGdeg]; dsimp [ell]; omega
  letI := adjacentBoxFintype hG ell
  change ‖_ - phaseCoefficient (ballBoxPhase hG (U.reflect d) D ell psi) 1 * _‖ ^ 2 ≤ _
  refine weighted_ball_prime_error_sq_le weil hG (U.reflect d) D S psi hB hwidth ?_
  intro P hPmem hP u hu
  by_cases hd : d = 0
  · have hUdeg : U.natDegree = 0 := by omega
    have hVdeg : V.natDegree = 0 := by omega
    have hU0 : U = 0 := by rw [eq_C_of_natDegree_eq_zero hUdeg, hU, C_0]
    have hV1 : V = 1 := by rw [eq_C_of_natDegree_eq_zero hVdeg, hV, C_1]
    subst U
    subst V
    simp only [one_mul, sub_zero] at hC
    have hCZ : (C * P.reverse).coeff (m + 1) = 0 := by
      obtain ⟨Q, rfl⟩ := hC
      rw [mul_assoc]
      rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    have hp : (S * P.reverse).coeff (m + 1) = (D * P.reverse).coeff ell := by
      rw [hS, add_mul, coeff_add, hCZ, zero_add, mul_assoc, ← hw,
        Nat.add_comm k ell, coeff_X_pow_mul]
    rw [ball_box_phase_at_jet hG _ D P ell psi hP u hu, hp]
    simp
  · have hPm := (ArithmeticEuler.mem_primes_iff.mp hPmem).2.1
    refine ball_box_phase_at_prime_jet hG (U.reflect d) D S C P m k ell psi hP hPm hw
      (by rw [hGdeg]; omega) ?_ ?_ hS u hu
    · rw [hGdeg]
      exact natDegree_reflect_le.trans (max_le le_rfl hdU)
    · unfold reverse
      rw [show (V.reflect (max U.natDegree V.natDegree)).natDegree = d from hGdeg]
      change X ^ (m + 2) ∣ (V.reflect d).reflect d * C - (U.reflect d).reflect d
      simpa only [reflect_reflect] using hC

#print axioms adjacent_specified_ball_error_le
end
end AdjacentDegreeExceptionalSet.Exceptional
