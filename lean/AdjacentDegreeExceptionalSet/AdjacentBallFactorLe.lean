/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentBallFactor
public import AdjacentDegreeExceptionalSet.SingleFactorLe

@[expose] public section

open scoped BigOperators
open Polynomial
open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section

theorem weighted_ball_prime_error_le (weil : WeilHayesF3Le)
    {G : TernaryPoly} (hG : G.Monic) (A D S : TernaryPoly)
    {ell m B : ℕ} (psi : AddChar (ZMod 3) ℂ)
    (hB : 2 ≤ B) (hwidth : G.natDegree + ell + B = m)
    [Fintype (BoxClass (ZMod 3) G ell)]
    (hphase : ∀ P ∈ primes (ZMod 3) m, ∀ (hP : P.Monic)
        (u : (Residue (ZMod 3) G)ˣ), u.val = modResidue (ZMod 3) G P →
      ballBoxPhase hG A D ell psi (Additive.ofMul (u, topClass (ZMod 3) ell P hP)) =
        psi ((S * P.reverse).coeff (m + 1))) :
    ‖(m : ℂ) * (∑ P ∈ primes (ZMod 3) m, psi ((S * P.reverse).coeff (m + 1))) -
        phaseCoefficient (ballBoxPhase hG A D ell psi) 1 * (3 : ℂ)^m‖ ≤
      Real.sqrt (Fintype.card (BoxClass (ZMod 3) G ell)) *
        ((m : ℝ) * (Real.sqrt 3)^m) := by
  rw [← weighted_ball_prime_sum_eq hG A D S ell m psi (by omega) hphase]
  exact single_factor_box_error_le weil hG hB hwidth _ (ball_box_phase_norm hG A D ell psi)

#print axioms weighted_ball_prime_error_le

end
end AdjacentDegreeExceptionalSet.Exceptional
