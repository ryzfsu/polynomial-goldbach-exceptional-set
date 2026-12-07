/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentBallCenterJet
public import AdjacentDegreeExceptionalSet.AdjacentUnitCenter
public import AdjacentDegreeExceptionalSet.AdjacentBoxCard
public import AdjacentDegreeExceptionalSet.BallKernel

@[expose] public section

open scoped BigOperators
open Polynomial
open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional
noncomputable section

noncomputable def adjacentBoxFintype {G : TernaryPoly} (hG : G.Monic) (ell : ℕ) :
    Fintype (BoxClass (ZMod 3) G ell) := by
  let e : Residue (ZMod 3) G ≃ (Fin G.natDegree → ZMod 3) :=
    (AdjoinRoot.powerBasisAux hG.ne_zero).equivFun.toEquiv
  letI : Finite (Residue (ZMod 3) G) := Finite.of_injective e e.injective
  let eTop : Truncated (ZMod 3) ell ≃ (Fin (ell + 1) → ZMod 3) := by
    change AdjoinRoot ((X : (ZMod 3)[X]) ^ (ell + 1)) ≃ _
    simpa only [natDegree_X_pow] using
      (AdjoinRoot.powerBasisAux' (monic_X_pow (R := ZMod 3) (ell + 1))).equivFun.toEquiv
  letI : Finite (Truncated (ZMod 3) ell) := Finite.of_injective eTop eTop.injective
  letI : Finite (Top (ZMod 3) ell) := Finite.of_injective
    (fun u : Top (ZMod 3) ell => u.val.val) (fun _ _ h => Subtype.ext (Units.ext h))
  exact Fintype.ofFinite _

private theorem weighted_ball_prime_error_sq (weil : WeilHayesF3)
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
    (weighted_ball_prime_error weil hG A D S psi hB hwidth hphase) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul,
    Nat.mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num)] at h
  apply h.trans
  have hc := adjacent_box_card_le hG ell
  rw [show m - B = G.natDegree + ell by omega]
  gcongr
  exact_mod_cast hc

/-- A frequency in a positive-degree ball has the corresponding principal coefficient as
its main term. The modulus-one center is treated by the separate unit phase lemma. -/
theorem positive_ball_uniform_prime_error (weil : WeilHayesF3)
    (S U V : TernaryPoly) {B m : ℕ} (hB : 2 ≤ B) (hm : 2 * B ≤ m)
    (hc : BallCenter B S U V) (hd : 0 < max U.natDegree V.natDegree)
    (psi : AddChar (ZMod 3) ℂ) :
    let d := max U.natDegree V.natDegree
    let ell := m - (B + d)
    ∃ (hG : (V.reflect d).Monic) (D : TernaryPoly),
      letI := adjacentBoxFintype hG ell
      ‖(m : ℂ) * (∑ P ∈ primes (ZMod 3) m, psi ((S * P.reverse).coeff (m + 1))) -
          phaseCoefficient (ballBoxPhase hG (U.reflect d) D ell psi) 1 * (3 : ℂ)^m‖ ^ 2 ≤
        (3 : ℝ) ^ (m - B) * ((m : ℝ)^2 * (3 : ℝ)^m) := by
  let d := max U.natDegree V.natDegree
  let ell := m - (B + d)
  obtain ⟨hdB, hV, _, _, hs⟩ := hc
  have hw : (B + d + 1) + ell = m + 1 := by dsimp [ell]; omega
  obtain ⟨hG, D, hp⟩ := positive_center_box_phase S U V d (B + d + 1) m ell
    hV (le_max_right _ _) (le_max_left _ _) hd (by omega) hw hs psi
  letI := adjacentBoxFintype hG ell
  refine ⟨hG, D, ?_⟩
  have hdeg := (reflect_center_denominator V d hV (le_max_right _ _)).2
  have hwidth : (V.reflect d).natDegree + ell + B = m := by rw [hdeg]; omega
  exact weighted_ball_prime_error_sq weil hG (U.reflect d) D S psi hB hwidth hp

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.positive_ball_uniform_prime_error
