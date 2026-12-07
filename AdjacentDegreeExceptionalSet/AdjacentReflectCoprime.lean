/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.BallKernel

@[expose] public section

open Polynomial

namespace AdjacentDegreeExceptionalSet.Exceptional

variable {K : Type*} [Field K]

private theorem reflect_factor {H P : K[X]} {d : ℕ} (hp : P.natDegree ≤ d)
    (hH : H ≠ 0) (hdiv : H ∣ P.reflect d) :
    H.reflect H.natDegree ∣ P := by
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨Q, hQ⟩ := hdiv
  have hQ0 : Q ≠ 0 := by
    intro he
    apply hP
    have hh := congrArg (reflect d) hQ
    simpa [he] using hh
  have hprod : H.natDegree + Q.natDegree ≤ d := by
    rw [← natDegree_mul hH hQ0, ← hQ]
    exact natDegree_reflect_le.trans (max_le le_rfl hp)
  have hr := reflect_mul H Q (le_refl H.natDegree)
    (show Q.natDegree ≤ d - H.natDegree by omega)
  rw [show H.natDegree + (d - H.natDegree) = d by omega, ← hQ, reflect_reflect] at hr
  exact ⟨_, hr⟩

theorem reflect_center_coprime {U V : K[X]} (hV : V ≠ 0) (hUV : IsCoprime U V) :
    IsCoprime (U.reflect (max U.natDegree V.natDegree))
      (V.reflect (max U.natDegree V.natDegree)) := by
  let d := max U.natDegree V.natDegree
  change IsCoprime (U.reflect d) (V.reflect d)
  apply IsRelPrime.isCoprime
  intro H hHU hHV
  have hcoeff : (U.reflect d).coeff 0 ≠ 0 ∨ (V.reflect d).coeff 0 ≠ 0 := by
    dsimp [d]
    by_cases h : U.natDegree ≤ V.natDegree
    · right
      rw [max_eq_right h, coeff_reflect, revAt_zero, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hV
    · left
      rw [max_eq_left (le_of_not_ge h), coeff_reflect, revAt_zero, ← leadingCoeff]
      apply leadingCoeff_ne_zero.mpr
      intro hz
      apply h
      simp [hz]
  have hH0 : H.coeff 0 ≠ 0 := by
    intro hh
    rcases hcoeff with hu | hv
    · obtain ⟨Q, hQ⟩ := hHU
      exact hu (by simp [hQ, mul_coeff_zero, hh])
    · obtain ⟨Q, hQ⟩ := hHV
      exact hv (by simp [hQ, mul_coeff_zero, hh])
  have hH : H ≠ 0 := by
    intro he
    exact hH0 (by simp [he])
  have hu := reflect_factor (le_max_left U.natDegree V.natDegree) hH hHU
  have hv := reflect_factor (le_max_right U.natDegree V.natDegree) hH hHV
  have hunit := (isRelPrime_iff_isCoprime.mpr hUV) hu hv
  have hrefl : (H.reflect H.natDegree).coeff H.natDegree = H.coeff 0 := by simp [coeff_reflect]
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_reflect_le (N := H.natDegree)).trans (max_self H.natDegree).le)
    (show (H.reflect H.natDegree).coeff H.natDegree ≠ 0 by rwa [hrefl])
  have hdegzero := isUnit_iff_degree_eq_zero.mp hunit
  rw [degree_eq_natDegree hunit.ne_zero] at hdegzero
  have hd0 : (H.reflect H.natDegree).natDegree = 0 := by exact_mod_cast hdegzero
  apply isUnit_iff_degree_eq_zero.mpr
  rw [degree_eq_natDegree hH, ← hdeg, hd0]
  rfl

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reflect_center_coprime
