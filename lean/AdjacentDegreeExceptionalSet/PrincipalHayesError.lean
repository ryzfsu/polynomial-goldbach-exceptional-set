/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.Moments.BoxProjection
public import AdjacentDegreeExceptionalSet.Core.UniversalMean

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.HayesCharacterEstimates

theorem adjacent_principal_prime_error {M : Poly (ZMod 3)} (hM : M.Monic)
    (ell m : ℕ) (hm : 2 ≤ m) (hd : M.natDegree < m) :
    ‖(m : ℂ) * (∑ P ∈ primes (ZMod 3) m,
      fullBoxValue (ZMod 3) (1 : FullBoxChar (ZMod 3) M ell) P) - (3 : ℂ)^m‖ ≤
      (m : ℝ) * (Real.sqrt 3)^m := by
  classical
  have hsum : (∑ P ∈ primes (ZMod 3) m,
      fullBoxValue (ZMod 3) (1 : FullBoxChar (ZMod 3) M ell) P) =
      ∑ _P ∈ primes (ZMod 3) m, (1 : ℂ) := by
    apply Finset.sum_congr rfl
    intro P hP
    unfold fullBoxValue
    dsimp only
    rw [dite_eq_left (ArithmeticEuler.mem_primes_iff.mp hP).1,
      dite_eq_left (show IsUnit (Ideal.Quotient.mk (Ideal.span {M}) P) from
        prime_mod_isUnit (ZMod 3) M hM m hd hP)]
    simp
  have hh := ArithmeticEuler.norm_primePowerCoeff_sub_weighted_primes_le_univ
    (K := ZMod 3) (fun _ => (1 : ℂ)) m (by omega) (by simp)
  rw [ArithmeticEuler.primePowerCoeff_one m (by omega), ZMod.card] at hh
  rw [hsum, norm_sub_rev]
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)

end AdjacentDegreeExceptionalSet.HayesCharacterEstimates

#print axioms AdjacentDegreeExceptionalSet.HayesCharacterEstimates.adjacent_principal_prime_error
