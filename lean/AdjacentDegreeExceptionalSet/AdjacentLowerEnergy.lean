/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentPrimeWeights
public import AdjacentDegreeExceptionalSet.AdjacentVarianceTransfer

@[expose] public section

open scoped BigOperators
open Polynomial

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem adjacentLowerWeight_energy {n : ℕ} (hn : 180 ≤ n) :
    (∑ x, adjacentLowerWeight n x ^ 2) ≤ ((n - 1 : ℕ) : ℝ) * 3 ^ (n - 1) := by
  classical
  let encode : AdjacentVectors n ↪ TernaryPoly :=
    ⟨fun x => X ^ (n - 1) + adjacentPolynomial x,
      fun _ _ h => Polynomial.injective_ofFn n (add_left_cancel h)⟩
  apply adjacent_lower_energy_of_prime_embedding (n - 1) (by omega) encode
  intro x
  let d := n - 1
  change adjacentLowerWeight n x = 0 ∨
    (adjacentLowerWeight n x = (d : ℝ) ∧ X ^ d + adjacentPolynomial x ∈ primes (ZMod 3) d)
  by_cases htop : (adjacentPolynomial x).coeff d = 0
  · by_cases hp : Irreducible (X ^ d + adjacentPolynomial x)
    · right
      refine ⟨by simp [adjacentLowerWeight, irrWeight, d, htop, hp],
        ArithmeticEuler.mem_primes_iff.mpr ⟨?_, ?_, hp⟩⟩
      all_goals
        have hcoeff : (X ^ d + adjacentPolynomial x).coeff d = 1 := by
          simp [htop]
        have hdeg : (X ^ d + adjacentPolynomial x).natDegree = d := by
          apply natDegree_eq_of_le_of_coeff_ne_zero
          · apply natDegree_le_iff_coeff_eq_zero.mpr
            intro i hi
            have hin : n ≤ i := by dsimp [d] at hi; omega
            have hne : i ≠ d := by omega
            simp [adjacentPolynomial, hin, hne, coeff_X_pow]
          · simp [hcoeff]
      · simpa [Monic, leadingCoeff, hdeg] using hcoeff
      · exact hdeg
    · left
      simp [adjacentLowerWeight, irrWeight, d, htop, hp]
  · left
    simp [adjacentLowerWeight, d, htop]

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacentLowerWeight_energy
