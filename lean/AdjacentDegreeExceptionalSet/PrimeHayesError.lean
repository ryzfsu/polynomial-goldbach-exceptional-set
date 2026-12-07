/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.Moments.WeilHayesF3
public import AdjacentDegreeExceptionalSet.Moments.BoxEuler

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.HayesCharacterEstimates

theorem adjacent_nonprincipal_prime_error (weil : WeilHayesF3)
    {M : Poly (ZMod 3)} (hM : M.Monic) {ell m B : ℕ}
    (hm : 0 < m) (hB : 2 ≤ B) (hwidth : M.natDegree + ell + B = m)
    (χ : FullBoxChar (ZMod 3) M ell) (hχ : χ ≠ 1) :
    ‖(m : ℂ) * ∑ P ∈ primes (ZMod 3) m, fullBoxValue (ZMod 3) χ P‖ ≤
      (m : ℝ) * (Real.sqrt 3)^m := by
  have hw : FullBoxHayesWeil (ZMod 3) := by
    intro G hG l c hc
    obtain ⟨r, hr, habs, hcoeff⟩ := weil G hG l c hc
    exact ⟨r, by omega, by simpa [ZMod.card] using habs, hcoeff⟩
  have hh := weighted_fullBoxPrime_bound hw hM hm χ hχ
  rw [ZMod.card] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show M.natDegree + ell + 2 ≤ m by omega)

end AdjacentDegreeExceptionalSet.HayesCharacterEstimates

#print axioms AdjacentDegreeExceptionalSet.HayesCharacterEstimates.adjacent_nonprincipal_prime_error
