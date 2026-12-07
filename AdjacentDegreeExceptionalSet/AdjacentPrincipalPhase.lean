/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentBallFactor

@[expose] public section

open scoped BigOperators
open Polynomial
open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional
noncomputable section

/-- The principal box coefficient separates the residue average from the top-jet average. -/
theorem ball_principal_phase_product {G : TernaryPoly} (hG : G.Monic)
    (A D : TernaryPoly) (ell : ℕ) (psi : AddChar (ZMod 3) ℂ)
    [Fintype ((Residue (ZMod 3) G)ˣ)] [Fintype (Top (ZMod 3) ell)]
    [Fintype (BoxClass (ZMod 3) G ell)] :
    phaseCoefficient (ballBoxPhase hG A D ell psi) 1 =
      ((∑ x : (Residue (ZMod 3) G)ˣ, psi (residueCoeff G A hG x.val)) *
       (∑ y : Top (ZMod 3) ell, psi (residualTopDigit D ell y.val.val))) /
        (Fintype.card (BoxClass (ZMod 3) G ell) : ℂ) := by
  classical
  have hs := Fintype.sum_equiv
    (Additive.toMul : BoxClass (ZMod 3) G ell ≃
      (Residue (ZMod 3) G)ˣ × Top (ZMod 3) ell)
    (ballBoxPhase hG A D ell psi)
    (fun u => psi (residueCoeff G A hG u.1.val) * psi (residualTopDigit D ell u.2.val.val))
    (fun x => by simp only [ballBoxPhase, AddChar.map_add_eq_mul])
  unfold phaseCoefficient
  simp only [AddChar.one_apply, map_one, mul_one]
  rw [hs, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.ball_principal_phase_product
