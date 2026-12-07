/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentBallFactor

@[expose] public section

open Polynomial
open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional
noncomputable section

theorem unit_center_box_phase (S : TernaryPoly) (k m ell : ℕ)
    (hwidth : k + ell = m + 1) (hS : (X : TernaryPoly) ^ k ∣ S)
    (psi : AddChar (ZMod 3) ℂ) :
    ∃ D : TernaryPoly,
      ∀ P ∈ primes (ZMod 3) m, ∀ (hP : P.Monic)
        (u : (Residue (ZMod 3) (1 : TernaryPoly))ˣ), u.val = modResidue (ZMod 3) 1 P →
        ballBoxPhase monic_one 0 D ell psi (Additive.ofMul (u, topClass (ZMod 3) ell P hP)) =
          psi ((S * P.reverse).coeff (m + 1)) := by
  obtain ⟨D, rfl⟩ := hS
  exact ⟨D, fun P _ hP u hu =>
    unit_ball_box_phase_at_prime_jet D P m k ell psi hP hwidth u hu⟩

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.unit_center_box_phase
