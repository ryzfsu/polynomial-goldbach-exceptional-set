/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.BallBoxPhase
public import AdjacentDegreeExceptionalSet.SingleFactor

@[expose] public section

open scoped BigOperators
open Polynomial
open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional
noncomputable section

theorem ball_box_phase_norm {G : TernaryPoly} (hG : G.Monic)
    (A D : TernaryPoly) (ell : ℕ) (psi : AddChar (ZMod 3) ℂ)
    (u : BoxClass (ZMod 3) G ell) : ‖ballBoxPhase hG A D ell psi u‖ = 1 := by
  unfold ballBoxPhase
  exact AddChar.norm_apply _ _

theorem weighted_ball_prime_sum_eq {G : TernaryPoly} (hG : G.Monic)
    (A D S : TernaryPoly) (ell m : ℕ) (psi : AddChar (ZMod 3) ℂ)
    (hd : G.natDegree < m) [Fintype (BoxClass (ZMod 3) G ell)]
    (hphase : ∀ P ∈ primes (ZMod 3) m, ∀ (hP : P.Monic)
        (u : (Residue (ZMod 3) G)ˣ), u.val = modResidue (ZMod 3) G P →
      ballBoxPhase hG A D ell psi (Additive.ofMul (u, topClass (ZMod 3) ell P hP)) =
        psi ((S * P.reverse).coeff (m + 1))) :
    (∑ u : BoxClass (ZMod 3) G ell,
        (((m : ℝ) * (fullBoxPrimeCount (ZMod 3) G ell m u : ℝ) : ℝ) : ℂ) *
          ballBoxPhase hG A D ell psi u) =
      (m : ℂ) * ∑ P ∈ primes (ZMod 3) m, psi ((S * P.reverse).coeff (m + 1)) := by
  classical
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [← Finset.mul_sum, sum_on_box_classes (ZMod 3) G ell m hG hd,
    ← Finset.sum_attach (primes (ZMod 3) m)]
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  exact hphase P.val P.property (ArithmeticEuler.mem_primes_iff.mp P.property).1
    (prime_mod_isUnit (ZMod 3) G hG m hd P.property).unit
    (IsUnit.unit_spec (prime_mod_isUnit (ZMod 3) G hG m hd P.property))

theorem weighted_ball_prime_error (weil : WeilHayesF3)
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
  exact single_factor_box_error weil hG hB hwidth _ (ball_box_phase_norm hG A D ell psi)

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.weighted_ball_prime_sum_eq
#print axioms AdjacentDegreeExceptionalSet.Exceptional.weighted_ball_prime_error
