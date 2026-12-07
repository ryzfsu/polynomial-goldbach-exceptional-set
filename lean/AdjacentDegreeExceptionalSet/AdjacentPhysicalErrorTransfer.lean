/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentMainVariance
public import AdjacentDegreeExceptionalSet.AdjacentUniformBallErrorLe

@[expose] public section

open scoped BigOperators
open Polynomial
open AdjacentDegreeExceptionalSet.Ternary AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section

/-- The prime sums in reverse-polynomial coordinates differ from the Fourier
transforms by the value of the frequency on the translated monic term. -/
def AdjacentFourierPrimeSumIdentity {n : ℕ} (s : AdjacentPrincipalSpectrum n) : Prop :=
  ∀ (χ : AddChar (AdjacentVectors n) ℂ) (m : ℕ), (m = n ∨ m = n - 1) →
    let S := X * adjacentPolynomial (s.character.symm χ)
    (if m = n then classFourier (adjacentUpperWeight n) χ
     else classFourier (adjacentLowerWeight n) χ) =
      s.psi (-(S.coeff (m + 1))) *
        ((m : ℂ) * ∑ P ∈ primes (ZMod 3) m, s.psi ((S * P.reverse).coeff (m + 1)))

theorem adjacent_physical_fourier_errors_of_prime_sum {n : ℕ} (hn : 180 ≤ n)
    (s : AdjacentPrincipalSpectrum n)
    (specified : ∀ (S U V C D : TernaryPoly) {B m : ℕ} (hB : 2 ≤ B) (hm : 2 * B ≤ m)
      (hc : BallCenter B S U V) (psi : AddChar (ZMod 3) ℂ)
    (hC : X ^ (m + 2) ∣ V * C - U)
    (hS : S = C + X ^ (B + max U.natDegree V.natDegree + 1) * D)
    (hG : (V.reflect (max U.natDegree V.natDegree)).Monic),
    let d := max U.natDegree V.natDegree
    let ell := m - (B + d)
    letI := adjacentBoxFintype hG ell
    ‖(m : ℂ) * (∑ P ∈ primes (ZMod 3) m, psi ((S * P.reverse).coeff (m + 1))) -
        phaseCoefficient (ballBoxPhase hG (U.reflect d) D ell psi) 1 * (3 : ℂ)^m‖ ^ 2 ≤
      (3 : ℝ) ^ (m - B) * ((m : ℝ)^2 * (3 : ℝ)^m))
    (hprime : AdjacentFourierPrimeSumIdentity s) : AdjacentPhysicalFourierErrors s := by
  have hB : 2 ≤ adjacentCutoff n := by dsimp [adjacentCutoff]; omega
  have hestimate (χ : AddChar (AdjacentVectors n) ℂ) (m : ℕ) (hm : m = n ∨ m = n - 1) :
      ‖(if m = n then classFourier (adjacentUpperWeight n) χ
          else classFourier (adjacentLowerWeight n) χ) -
        (if m = n then s.upper χ else s.lower χ)‖ ^ 2 ≤
      (m : ℝ)^2 * ((3 : ℝ)^m)^2 / 3 ^ adjacentCutoff n := by
    have hmB : 2 * adjacentCutoff n ≤ m := by
      rcases hm with rfl | rfl <;> dsimp [adjacentCutoff] <;> omega
    let S := X * adjacentPolynomial (s.character.symm χ)
    obtain ⟨U, V, C, D, hc, hC, hS, hG, hprincipal⟩ := s.box_coefficient χ m hm
    have hbound := specified S U V C D hB hmB hc s.psi hC hS hG
    have hnorm : ‖s.psi (-(S.coeff (m + 1)))‖ = 1 := by
      let a := -(S.coeff (m + 1))
      have h3 : a + (a + a) = 0 := by
        calc
          a + (a + a) = (3 : ZMod 3) * a := by ring
          _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
      have hcube : s.psi a ^ 3 = 1 := by
        rw [pow_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, h3, AddChar.map_zero_eq_one]
      have hncube : ‖s.psi a‖ ^ 3 = 1 := by rw [← norm_pow, hcube, norm_one]
      nlinarith [norm_nonneg (s.psi a), sq_nonneg (‖s.psi a‖ - 1)]
    rw [hprime χ m hm, hprincipal, ← mul_sub, norm_mul, hnorm, one_mul]
    refine hbound.trans_eq ?_
    have hpow : (3 : ℝ) ^ (m - adjacentCutoff n) * 3 ^ adjacentCutoff n = 3 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    apply (eq_div_iff (by positivity : (3 : ℝ) ^ adjacentCutoff n ≠ 0)).2
    calc
      _ = (m : ℝ)^2 * (3 : ℝ)^m * ((3 : ℝ)^(m - adjacentCutoff n) * 3 ^ adjacentCutoff n) := by ring
      _ = _ := by rw [hpow]; ring
  constructor
  · intro χ
    simpa using hestimate χ n (Or.inl rfl)
  · intro χ
    have hne : n - 1 ≠ n := by omega
    simpa only [ite_eq_right hne] using hestimate χ (n - 1) (Or.inr rfl)

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_physical_fourier_errors_of_prime_sum
