/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.BallTop
public import AdjacentDegreeExceptionalSet.QuotientPhase
public import AdjacentDegreeExceptionalSet.Moments.BoxProjection

@[expose] public section

open Polynomial
open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- The residual phase only depends on the top jet of the reversed polynomial. -/
noncomputable def residualTopDigit (D : TernaryPoly) (ell : ℕ) :
    Truncated (ZMod 3) ell →+ ZMod 3 :=
  QuotientAddGroup.lift (Ideal.span ({X ^ (ell + 1)} : Set TernaryPoly)).toAddSubgroup
    { toFun := fun R => (D * R).coeff ell
      map_zero' := by simp
      map_add' := fun R S => by simp [mul_add, coeff_add] }
    (by
      intro R hR
      change (D * R).coeff ell = 0
      exact X_pow_dvd_iff.mp
        (dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp hR) D) ell (by omega))

/-- The center residue and the residual top jet give the phase of a box. -/
noncomputable def ballBoxPhase {G : TernaryPoly} (hG : G.Monic)
    (A D : TernaryPoly) (ell : ℕ) (psi : AddChar (ZMod 3) ℂ) :
    BoxClass (ZMod 3) G ell → ℂ :=
  fun u => psi (residueCoeff G A hG u.toMul.1.val +
    residualTopDigit D ell u.toMul.2.val.val)

theorem ball_box_phase_at_jet {G : TernaryPoly} (hG : G.Monic)
    (A D P : TernaryPoly) (ell : ℕ) (psi : AddChar (ZMod 3) ℂ)
    (hP : P.Monic) (u : (Residue (ZMod 3) G)ˣ)
    (hu : u.val = modResidue (ZMod 3) G P) :
    ballBoxPhase hG A D ell psi (Additive.ofMul (u, topClass (ZMod 3) ell P hP)) =
      psi (((A * P) %ₘ G).coeff (G.natDegree - 1) + (D * P.reverse).coeff ell) := by
  unfold ballBoxPhase
  change psi (residueCoeff G A hG u.val + residualTopDigit D ell
    (truncMk (ZMod 3) ell P.reverse)) = _
  rw [hu]
  rfl

/-- A finite center jet and a residual top jet recover the original Laurent digit. -/
theorem ball_box_phase_at_prime_jet {G : TernaryPoly} (hG : G.Monic)
    (A D S C P : TernaryPoly) (m k ell : ℕ) (psi : AddChar (ZMod 3) ℂ)
    (hP : P.Monic) (hPm : P.natDegree = m) (hwidth : k + ell = m + 1)
    (hGpos : 0 < G.natDegree) (hA : A.natDegree ≤ G.natDegree)
    (hC : (X : TernaryPoly) ^ (m + 2) ∣ G.reverse * C - reflect G.natDegree A)
    (hS : S = C + X ^ k * D)
    (u : (Residue (ZMod 3) G)ˣ) (hu : u.val = modResidue (ZMod 3) G P) :
    ballBoxPhase hG A D ell psi (Additive.ofMul (u, topClass (ZMod 3) ell P hP)) =
      psi ((S * P.reverse).coeff (m + 1)) := by
  have hres : ((X ^ k * D) * P.reverse).coeff (m + 1) = (D * P.reverse).coeff ell := by
    rw [← hwidth, mul_assoc, Nat.add_comm k ell, coeff_X_pow_mul]
  have hlt : ((A * P) %ₘ G).degree < (G.natDegree : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hG.ne_zero] using degree_modByMonic_lt (A * P) hG
  have hQ : ((A * P) /ₘ G).natDegree ≤ m := by
    rw [natDegree_divByMonic _ hG]
    have hmul := natDegree_mul_le (p := A) (q := P)
    omega
  have hG0 : (reflect G.natDegree G).coeff 0 = 1 := by
    change G.reverse.coeff 0 = 1
    simp [hG.leadingCoeff]
  have hdiv : A * P = ((A * P) /ₘ G) * G + (A * P) %ₘ G := by
    simpa only [add_comm, mul_comm] using (modByMonic_add_div (A * P) G).symm
  have hcenter := reciprocal_center_jet_phase A G P ((A * P) /ₘ G) ((A * P) %ₘ G) C
    G.natDegree m hGpos hA le_rfl hPm hQ hG0 hlt hdiv hC
  rw [ball_box_phase_at_jet hG A D P ell psi hP u hu, hS, add_mul, coeff_add,
    hres, hcenter]

theorem unit_ball_box_phase_at_prime_jet
    (D P : TernaryPoly) (m k ell : ℕ) (psi : AddChar (ZMod 3) ℂ)
    (hP : P.Monic) (hwidth : k + ell = m + 1)
    (u : (Residue (ZMod 3) (1 : TernaryPoly))ˣ)
    (hu : u.val = modResidue (ZMod 3) 1 P) :
    ballBoxPhase monic_one 0 D ell psi (Additive.ofMul (u, topClass (ZMod 3) ell P hP)) =
      psi (((X ^ k * D) * P.reverse).coeff (m + 1)) := by
  rw [ball_box_phase_at_jet monic_one 0 D P ell psi hP u hu, ← hwidth,
    mul_assoc, Nat.add_comm k ell, coeff_X_pow_mul]
  simp

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.ball_box_phase_at_jet
#print axioms AdjacentDegreeExceptionalSet.Exceptional.ball_box_phase_at_prime_jet
#print axioms AdjacentDegreeExceptionalSet.Exceptional.unit_ball_box_phase_at_prime_jet
