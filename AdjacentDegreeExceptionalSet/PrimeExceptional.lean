/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.ExceptionalBound
public import AdjacentDegreeExceptionalSet.Core.PrimeBridge
public import AdjacentDegreeExceptionalSet.Core.PrincipalEuler

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section

local notation "K" => ZMod 3

def weightedPrimeCount (n : ℕ) (F : Poly K) : ℝ :=
  ↑(∑ P ∈ monics K (n-1), irrWeight K (n-1) P * irrWeight K n (F-P))

theorem ternary_exception_count_of_bessel (n N : ℕ) (H : ℝ) (main : Poly K → ℝ)
    (hn : 2 ≤ n)
    (hmain : N ≤ n → ∀ F ∈ monics K n, (3 : ℝ)^n / 60 ≤ main F)
    (hbudget : N ≤ n → (∑ F ∈ monics K n, (weightedPrimeCount n F - main F)^2) ≤
      75 * H^2 * (n : ℝ)^3 * ((3 : ℝ)^n)^2 * Real.sqrt ((3 : ℝ)^n)) :
    (((monics K n).filter fun F => reprCount K n F = 0).card : ℝ) ≤
      min (3 ^ n) (max (Real.sqrt ((3 : ℝ)^N)) (270000 * H^2) *
        (n : ℝ)^3 * Real.sqrt ((3 : ℝ)^n)) := by
  classical
  have hcard : ((monics K n).card : ℝ) ≤ 3 ^ n := by
    rw [ArithmeticEuler.monics_card, ZMod.card]
    norm_cast
  have hfilter : (monics K n).filter (fun F => reprCount K n F = 0) =
      (monics K n).filter (fun F => weightedPrimeCount n F = 0) := by
    ext F
    simp only [Finset.mem_filter, weightedPrimeCount, reflected_weighted_count,
      Nat.cast_eq_zero, Nat.mul_eq_zero]
    have h1 : n - 1 ≠ 0 := by omega
    have h2 : n ≠ 0 := by omega
    simp [h1, h2]
  rw [hfilter]
  exact ternary_zero_count_of_bessel (monics K n) (weightedPrimeCount n) main
    n N H hn hcard hmain hbudget

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.ternary_exception_count_of_bessel
