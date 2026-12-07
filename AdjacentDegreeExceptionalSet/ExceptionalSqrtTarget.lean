/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.PrimeExceptional

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section

open Classical in
def ExceptionalSetBound : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (((monics (ZMod 3) n).filter fun F => reprCount (ZMod 3) n F = 0).card : ℝ) ≤
      min (3 ^ n) ((3 : ℝ)^90 * (n : ℝ)^3 * Real.sqrt ((3 : ℝ)^n))

/-- The actual main term and variance sufficient for the frozen exceptional-set target. -/
def ExceptionalMainVariance : Prop :=
  ∀ n : ℕ, 180 ≤ n → ∃ main : Poly (ZMod 3) → ℝ,
    (∀ F ∈ monics (ZMod 3) n, (3 : ℝ)^n / 24 ≤ main F) ∧
    (∑ F ∈ monics (ZMod 3) n, (weightedPrimeCount n F - main F)^2) ≤
      4 * (n : ℝ)^3 * ((3 : ℝ)^n)^2 * Real.sqrt ((3 : ℝ)^n)

theorem exceptionalSqrt_of_mainVariance (h : ExceptionalMainVariance) : ExceptionalSetBound := by
  classical
  intro n hn
  let main : Poly (ZMod 3) → ℝ :=
    if hlarge : 180 ≤ n then Classical.choose (h n hlarge) else 0
  have hs (hl : 180 ≤ n) := Classical.choose_spec (h n hl)
  have hm (hl : 180 ≤ n) (F) (hF : F ∈ monics (ZMod 3) n) :
      (3 : ℝ)^n / 60 ≤ main F := by
    rw [show main = Classical.choose (h n hl) by simp [main, hl]]
    exact le_trans (by
      have hp : 0 ≤ (3 : ℝ)^n := by positivity
      linarith)
      ((hs hl).1 F hF)
  have hb (hl : 180 ≤ n) :
      (∑ F ∈ monics (ZMod 3) n, (weightedPrimeCount n F - main F)^2) ≤
        75 * (1 : ℝ)^2 * (n : ℝ)^3 * ((3 : ℝ)^n)^2 * Real.sqrt ((3 : ℝ)^n) := by
    rw [show main = Classical.choose (h n hl) by simp [main, hl]]
    apply ((hs hl).2).trans
    gcongr <;> norm_num
  have hcount := ternary_exception_count_of_bessel n 180 1 main hn hm hb
  have he : Real.sqrt ((3 : ℝ)^180) = (3 : ℝ)^90 := by
    rw [show (3 : ℝ)^180 = ((3 : ℝ)^90)^2 by ring, Real.sqrt_sq (by positivity)]
  simpa only [he, one_pow, mul_one, max_eq_left (by norm_num : (270000 : ℝ) ≤ 3^90)] using hcount

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.exceptionalSqrt_of_mainVariance
