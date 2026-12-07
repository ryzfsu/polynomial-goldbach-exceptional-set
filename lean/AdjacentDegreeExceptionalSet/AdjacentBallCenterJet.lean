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

/-- A normalized reciprocal denominator reflects to a monic polynomial of the ball degree. -/
theorem reflect_center_denominator (V : TernaryPoly) (d : ℕ)
    (hV : V.coeff 0 = 1) (hd : V.natDegree ≤ d) :
    (V.reflect d).Monic ∧ (V.reflect d).natDegree = d := by
  have hc : (V.reflect d).coeff d = 1 := by simp [coeff_reflect, hV]
  have hn := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_reflect_le (p := V) (N := d)).trans (max_le le_rfl hd))
    (by rw [hc]; exact one_ne_zero)
  exact ⟨by simpa [Monic, leadingCoeff, hn] using hc, hn⟩

/-- The phase on each ball comes from the reflected center and one residual top jet. -/
theorem positive_center_box_phase (S U V : TernaryPoly) (d k m ell : ℕ)
    (hV : V.coeff 0 = 1) (hdV : V.natDegree ≤ d) (hdU : U.natDegree ≤ d)
    (hd : 0 < d) (hk : k ≤ m + 2) (hwidth : k + ell = m + 1)
    (hS : (X : TernaryPoly) ^ k ∣ V * S - U)
    (psi : AddChar (ZMod 3) ℂ) :
    ∃ (hG : (V.reflect d).Monic) (D : TernaryPoly),
      ∀ P ∈ primes (ZMod 3) m, ∀ (hP : P.Monic)
        (u : (Residue (ZMod 3) (V.reflect d))ˣ), u.val = modResidue (ZMod 3) (V.reflect d) P →
        ballBoxPhase hG (U.reflect d) D ell psi (Additive.ofMul (u, topClass (ZMod 3) ell P hP)) =
          psi ((S * P.reverse).coeff (m + 1)) := by
  obtain ⟨hG, hGdeg⟩ := reflect_center_denominator V d hV hdV
  obtain ⟨C, _, hC⟩ := reciprocal_center_jet_exists V U (m + 2) hV
  have hs := reciprocal_ball_center_precision V S C U k hV hS
    ((pow_dvd_pow _ hk).trans hC)
  obtain ⟨D, hD⟩ := hs
  refine ⟨hG, D, ?_⟩
  intro P hPmem hP u hu
  have hm := (ArithmeticEuler.mem_primes_iff.mp hPmem).2.1
  refine ball_box_phase_at_prime_jet hG (U.reflect d) D S C P m k ell psi hP hm hwidth
    (by rwa [hGdeg]) ?_ ?_ ?_ u hu
  · rw [hGdeg]
    exact natDegree_reflect_le.trans (max_le le_rfl hdU)
  · unfold reverse
    simpa only [hGdeg, reflect_reflect] using hC
  · calc
      S = C + (S - C) := by ring
      _ = C + X ^ k * D := by rw [hD]

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reflect_center_denominator
#print axioms AdjacentDegreeExceptionalSet.Exceptional.positive_center_box_phase
