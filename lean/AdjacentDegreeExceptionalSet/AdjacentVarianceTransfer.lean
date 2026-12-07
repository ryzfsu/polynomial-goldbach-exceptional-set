/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentVariance
public import AdjacentDegreeExceptionalSet.Core.UniversalMean

@[expose] public section

open scoped BigOperators
open AdjacentDegreeExceptionalSet.Ternary

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- A degree weight on an injectively encoded subset of the primes has bounded energy. -/
theorem adjacent_lower_energy_of_prime_embedding {G : Type*} [Fintype G]
    (d : ℕ) (hd : 0 < d) (encode : G ↪ Poly (ZMod 3)) (lower : G → ℝ)
    (hlower : ∀ x, lower x = 0 ∨
      (lower x = (d : ℝ) ∧ encode x ∈ primes (ZMod 3) d)) :
    (∑ x, lower x ^ 2) ≤ (d : ℝ) * 3 ^ d := by
  classical
  let support := (Finset.univ : Finset G).filter (fun x => lower x ≠ 0)
  have hsupport : support.map encode ⊆ primes (ZMod 3) d := by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hP
    exact ((hlower x).resolve_left (Finset.mem_filter.mp hx).2).2
  have hsize : support.card ≤ (primes (ZMod 3) d).card := by
    simpa using Finset.card_le_card hsupport
  have hcard := ArithmeticEuler.weighted_prime_card_le_univ (K := ZMod 3) d hd
  rw [ZMod.card] at hcard
  calc
    _ = ∑ x ∈ support, lower x ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : lower x = 0 <;> simp [hx]
    _ = ∑ _x ∈ support, (d : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [((hlower x).resolve_left (Finset.mem_filter.mp hx).2).1]
    _ = (d : ℝ) * ((d : ℝ) * support.card) := by
      simp [nsmul_eq_mul]
      ring
    _ ≤ (d : ℝ) * 3 ^ d := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsize' : (support.card : ℝ) ≤ ((primes (ZMod 3) d).card : ℝ) := by
        exact_mod_cast hsize
      exact (mul_le_mul_of_nonneg_left hsize' (Nat.cast_nonneg d)).trans hcard

/-- Transfer the Fourier estimates to the weighted prime residual on monic targets. -/
theorem adjacent_variance_transfer {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 180 ≤ n) (target : Poly (ZMod 3) → G)
    (hinj : Set.InjOn target ↑(monics (ZMod 3) n))
    (upper lower main : G → ℝ) (principalUpper principalLower : AddChar G ℂ → ℂ)
    (hcard : (Fintype.card G : ℝ) = 3 ^ n)
    (hupper : ∀ χ, ‖classFourier upper χ - principalUpper χ‖ ^ 2 ≤
      (n : ℝ) ^ 2 * ((3 : ℝ)^n) ^ 2 / 3 ^ ((n - 1) / 2))
    (hlower : ∀ χ, ‖classFourier lower χ - principalLower χ‖ ^ 2 ≤
      ((n - 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ)^(n - 1)) ^ 2 / 3 ^ ((n - 1) / 2))
    (hprincipal : ∑ χ, ‖principalUpper χ‖ ^ 2 ≤
      5 * ((((n - 1) / 2 : ℕ) : ℝ) + 1) * ((3 : ℝ)^n) ^ 2)
    (henergy : ∑ x, lower x ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * 3 ^ (n - 1))
    (hmain : ∀ χ, classFourier main χ = principalUpper χ * principalLower χ)
    (hcount : ∀ F ∈ monics (ZMod 3) n,
      additiveConvolution upper lower (target F) = weightedPrimeCount n F) :
    (∑ F ∈ monics (ZMod 3) n, (weightedPrimeCount n F - main (target F)) ^ 2) ≤
      4 * (n : ℝ) ^ 3 * ((3 : ℝ)^n) ^ 2 * Real.sqrt ((3 : ℝ)^n) := by
  classical
  let B := (n - 1) / 2
  let p : ℝ := 3 ^ n
  let q : ℝ := 3 ^ (n - 1)
  let s : ℝ := 3 ^ B
  let budget := 4 * (n : ℝ) ^ 3 * p ^ 2 * Real.sqrt p
  have hmass : ∑ χ, ‖classFourier lower χ‖ ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * p * q := by
    rw [class_parseval, hcard]
    change p * (∑ x, lower x ^ 2) ≤ ((n - 1 : ℕ) : ℝ) * p * q
    calc
      _ ≤ p * (((n - 1 : ℕ) : ℝ) * q) :=
        mul_le_mul_of_nonneg_left henergy (by dsimp [p]; positivity)
      _ = _ := by ring
  have hbudget := convolution_bessel ((monics (ZMod 3) n).image target)
    upper lower main principalUpper principalLower
    ((n : ℝ) ^ 2 * p ^ 2 / s) (((n - 1 : ℕ) : ℝ) ^ 2 * q ^ 2 / s)
    (5 * ((B : ℝ) + 1) * p ^ 2) (((n - 1 : ℕ) : ℝ) * p * q) budget
    hupper hlower (by dsimp [p, s, B]; positivity) (by dsimp [q, s, B]; positivity)
    hprincipal hmass hmain (by rw [hcard]; exact adjacent_variance_arithmetic n hn)
  rw [Finset.sum_image (fun _ hF _ hG h => hinj hF hG h)] at hbudget
  calc
    _ = ∑ F ∈ monics (ZMod 3) n,
        (additiveConvolution upper lower (target F) - main (target F)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro F hF
      rw [hcount F hF]
    _ ≤ _ := hbudget

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_variance_transfer
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_lower_energy_of_prime_embedding
