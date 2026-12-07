/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.PrincipalHayesError
public import AdjacentDegreeExceptionalSet.PrimeHayesError
public import AdjacentDegreeExceptionalSet.PhaseL1

@[expose] public section

open scoped BigOperators
open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem single_factor_box_error (weil : WeilHayesF3)
    {M : Poly (ZMod 3)} (hM : M.Monic) {ell m B : ℕ}
    (hB : 2 ≤ B) (hwidth : M.natDegree + ell + B = m)
    [Fintype (BoxClass (ZMod 3) M ell)] (phase : BoxClass (ZMod 3) M ell → ℂ)
    (hp : ∀ x, ‖phase x‖ = 1) :
    ‖(∑ x : BoxClass (ZMod 3) M ell,
        (((m : ℝ) * (fullBoxPrimeCount (ZMod 3) M ell m x : ℝ) : ℝ) : ℂ) * phase x) -
        phaseCoefficient phase 1 * (3 : ℂ)^m‖ ≤
      Real.sqrt (Fintype.card (BoxClass (ZMod 3) M ell)) *
        ((m : ℝ) * (Real.sqrt 3)^m) := by
  classical
  apply hayes_expansion_error Finset.univ _ id phase ((3 : ℂ)^m)
    _ _ (phase_l1_le_sqrt_card phase hp) (by positivity)
  intro χ
  change ‖Ternary.classFourier (fun x => (m : ℝ) *
    (fullBoxPrimeCount (ZMod 3) M ell m x : ℝ)) χ -
    (if χ = 1 then (3 : ℂ)^m else 0)‖ ≤ _
  rw [box_prime_transform (ZMod 3) M ell m hM (by omega)]
  by_cases hχ : χ = 1
  · subst χ
    simpa using adjacent_principal_prime_error hM ell m (by omega) (by omega)
  · simpa [hχ] using adjacent_nonprincipal_prime_error weil hM (by omega) hB hwidth χ hχ

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.single_factor_box_error
