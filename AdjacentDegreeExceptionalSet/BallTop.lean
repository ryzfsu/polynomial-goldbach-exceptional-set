/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.Moments.FullBoxModel
public import AdjacentDegreeExceptionalSet.TopAverage

@[expose] public section

open Polynomial
open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

abbrev TernaryPoly := (ZMod 3)[X]

/-- The digits of the reciprocal phase begin after the precision of the ball.
The residual polynomial is the jet divided by that power of `X`. -/
theorem reciprocal_ball_top_coefficient (P residual : TernaryPoly)
    (precision ell : ℕ) (hP : P.Monic) :
    ((X ^ precision * residual) * P.reverse).coeff (ell + precision) =
      residual.coeff ell +
        ∑ i : Fin ell, residual.coeff (ell - (i.val + 1)) *
          P.reverse.coeff (i.val + 1) := by
  rw [mul_assoc, coeff_X_pow_mul, mul_comm residual P.reverse, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_succ]
  simp [hP.leadingCoeff, mul_comm]

/-- On each reciprocal ball the residual phase factors through the Hayes top class. -/
theorem reciprocal_ball_phase_factors_top (P Q beta : TernaryPoly)
    (precision ell : ℕ) (hP : P.Monic) (hQ : Q.Monic)
    (hbeta : (X : TernaryPoly) ^ precision ∣ beta)
    (htop : AdjacentDegreeExceptionalSet.HayesCharacterEstimates.topClass (ZMod 3) ell P hP =
      AdjacentDegreeExceptionalSet.HayesCharacterEstimates.topClass (ZMod 3) ell Q hQ) :
    (beta * P.reverse).coeff (ell + precision) =
      (beta * Q.reverse).coeff (ell + precision) := by
  obtain ⟨residual, rfl⟩ := hbeta
  rw [reciprocal_ball_top_coefficient _ _ _ _ hP,
    reciprocal_ball_top_coefficient _ _ _ _ hQ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(AdjacentDegreeExceptionalSet.HayesCharacterEstimates.topClass_eq_iff (ZMod 3) ell P Q hP hQ).mp
    htop _ (Nat.succ_le_of_lt i.isLt)]

/-- The averaged residual ball phase uses precisely the residual coefficients below
the leading monic term. -/
theorem reciprocal_ball_digit_average (residual : TernaryPoly) (ell : ℕ)
    (psi : AddChar (ZMod 3) ℂ) (hinj : Function.Injective psi) :
    (∑ digits : Fin ell → ZMod 3,
      psi (residual.coeff ell +
        ∑ i : Fin ell, residual.coeff (ell - (i.val + 1)) * digits i)) /
      (Fintype.card (Fin ell → ZMod 3) : ℂ) =
      if (fun i : Fin ell => residual.coeff (ell - (i.val + 1))) = 0
      then psi (residual.coeff ell) else 0 := by
  simp only [psi.map_add_eq_mul]
  exact reciprocal_digit_average _ psi hinj _

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_ball_top_coefficient
#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_ball_phase_factors_top
#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_ball_digit_average

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- Division in the ordinary coordinate becomes a quotient plus a term whose
first possibly nonzero reciprocal digit has index `m + 1`. -/
theorem reciprocal_center_division (A G P H R : TernaryPoly) (d m : ℕ)
    (hA : A.natDegree ≤ d) (hG : G.natDegree ≤ d)
    (hP : P.natDegree = m) (hH : H.natDegree ≤ m)
    (hdiv : A * P = H * G + R) :
    reflect d A * P.reverse =
      reflect m H * reflect d G + reflect (d + m) R := by
  have hPm : P.natDegree ≤ m := hP.le
  have hl := reflect_mul A P hA hPm
  have hr := reflect_mul H G hH hG
  rw [show P.reverse = reflect m P by rw [Polynomial.reverse, hP]]
  rw [← hl, hdiv, reflect_add, add_comm d m, hr, add_comm m d]

/-- At the first Laurent digit, the reflected remainder has exactly the
coefficient used by the finite Ramanujan phase. -/
theorem reciprocal_center_remainder_digit (R : TernaryPoly) (d m : ℕ)
    (hd : 0 < d) :
    (reflect (d + m) R).coeff (m + 1) = R.coeff (d - 1) := by
  rw [coeff_reflect, revAt_le (by omega)]
  congr 1
  omega

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_center_division
#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_center_remainder_digit

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- Multiplication by a normalized reciprocal denominator preserves remaining
precision. The triangular recurrence also applies to finite jets. -/
theorem normalized_denominator_precision (V beta : TernaryPoly) (k : ℕ)
    (hV : V.coeff 0 = 1) (hprod : (X : TernaryPoly) ^ k ∣ V * beta) :
    (X : TernaryPoly) ^ k ∣ beta := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hp := X_pow_dvd_iff.mp hprod j hj
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at hp
    have hz : (∑ i : Fin j, V.coeff (i.val + 1) *
        beta.coeff (j - (i.val + 1))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [ih _ (by omega) (by omega), mul_zero]
    simpa [hV, hz] using hp

/-- The finite jet and a reciprocal center representative differ only beyond
the precision of their common ball. -/
theorem reciprocal_ball_center_precision (V S C U : TernaryPoly) (k : ℕ)
    (hV : V.coeff 0 = 1)
    (hS : (X : TernaryPoly) ^ k ∣ V * S - U)
    (hC : (X : TernaryPoly) ^ k ∣ V * C - U) :
    (X : TernaryPoly) ^ k ∣ S - C := by
  apply normalized_denominator_precision V _ k hV
  have h := hS.sub hC
  convert h using 1 <;> ring

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.normalized_denominator_precision
#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_ball_center_precision

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- Every normalized reciprocal denominator has a quotient jet at finite precision. -/
theorem reciprocal_center_jet_exists (V U : TernaryPoly) (k : ℕ)
    (hV : V.coeff 0 = 1) : ∃ C : TernaryPoly,
    C.natDegree < k + 1 ∧ (X : TernaryPoly) ^ k ∣ V * C - U := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨C, hCdeg, hC⟩ := ih
    let c := (U - V * C).coeff k
    refine ⟨C + Polynomial.C c * X ^ k, ?_, ?_⟩
    · have hdeg : (Polynomial.C c * X ^ k).natDegree ≤ k :=
        by
          calc
            _ ≤ (Polynomial.C c).natDegree + ((X : TernaryPoly) ^ k).natDegree := natDegree_mul_le
            _ = k := by simp
      have hc : C.natDegree ≤ k := Nat.lt_succ_iff.mp hCdeg
      exact (natDegree_add_le_of_le hc hdeg).trans_lt (by simp)
    · apply X_pow_dvd_iff.mpr
      intro j hj
      have he : V * (C + Polynomial.C c * X ^ k) - U =
          (V * C - U) + (V * Polynomial.C c) * X ^ k := by ring
      rw [he, coeff_add, coeff_mul_X_pow']
      by_cases hjk : j < k
      · rw [ite_eq_right (by omega), X_pow_dvd_iff.mp hC j hjk, add_zero]
      · have hjk' : j = k := by omega
        subst j
        simp only [le_refl, ite_true, Nat.sub_self, coeff_mul, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton, coeff_C_zero, hV, one_mul, c, coeff_sub]
        ring

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_center_jet_exists

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- The first surviving digit of a quotient agrees with the first surviving
digit of its numerator when the denominator has constant term one. -/
theorem normalized_denominator_first_digit (V Q : TernaryPoly) (k : ℕ)
    (hV : V.coeff 0 = 1) (h : (X : TernaryPoly) ^ k ∣ V * Q) :
    Q.coeff k = (V * Q).coeff k := by
  have hQ := normalized_denominator_precision V Q k hV h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
  have hz : (∑ i : Fin k, V.coeff (i.val + 1) *
      Q.coeff (k - (i.val + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [X_pow_dvd_iff.mp hQ _ (by omega), mul_zero]
  simp [hV, hz]

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.normalized_denominator_first_digit

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- The center jet has the finite residue phase at the relevant Laurent digit. -/
theorem reciprocal_center_jet_phase (A G P H R C : TernaryPoly) (d m : ℕ)
    (hd : 0 < d) (hA : A.natDegree ≤ d) (hG : G.natDegree ≤ d)
    (hP : P.natDegree = m) (hH : H.natDegree ≤ m)
    (hG0 : (reflect d G).coeff 0 = 1)
    (hR : R.degree < (d : WithBot ℕ))
    (hdiv : A * P = H * G + R)
    (hC : (X : TernaryPoly) ^ (m + 2) ∣ reflect d G * C - reflect d A) :
    (C * P.reverse).coeff (m + 1) = R.coeff (d - 1) := by
  let V := reflect d G
  let Q := C * P.reverse - reflect m H
  let T := reflect (d + m) R
  have he : V * Q - T = (V * C - reflect d A) * P.reverse := by
    dsimp [V, Q, T]
    linear_combination reciprocal_center_division A G P H R d m hA hG hP hH hdiv
  have hclose : (X : TernaryPoly) ^ (m + 2) ∣ V * Q - T :=
    he.symm ▸ dvd_mul_of_dvd_left hC _
  have htrunc : (X : TernaryPoly) ^ (m + 1) ∣ T := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    dsimp [T]
    rw [coeff_reflect, revAt_le (by omega)]
    apply coeff_eq_zero_of_degree_lt
    exact hR.trans_le (by exact_mod_cast (show d ≤ d + m - j by omega))
  have hVQ : (X : TernaryPoly) ^ (m + 1) ∣ V * Q := by
    have hh := ((pow_dvd_pow X (show m + 1 ≤ m + 2 by omega)).trans hclose).add htrunc
    simpa using hh
  have hmatch := X_pow_dvd_iff.mp hclose (m + 1) (by omega)
  rw [coeff_sub, sub_eq_zero] at hmatch
  have hH0 : (reflect m H).coeff (m + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_reflect_le.trans_lt (by simpa [max_eq_left hH]))
  calc
    (C * P.reverse).coeff (m + 1) = Q.coeff (m + 1) := by simp [Q, hH0]
    _ = (V * Q).coeff (m + 1) := normalized_denominator_first_digit V Q _ hG0 hVQ
    _ = T.coeff (m + 1) := hmatch
    _ = R.coeff (d - 1) := reciprocal_center_remainder_digit R d m hd

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_center_jet_phase
