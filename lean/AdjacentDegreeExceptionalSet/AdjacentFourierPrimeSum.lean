/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentPrimePhase

@[expose] public section

open scoped BigOperators
open Polynomial AdjacentDegreeExceptionalSet.Ternary AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem adjacent_fourier_prime_sum {n : ℕ} (hn : 2 ≤ n) (s : AdjacentPrincipalSpectrum n)
    (χ : AddChar (AdjacentVectors n) ℂ) (m : ℕ) (hm : m = n ∨ m = n - 1) :
    let S := X * adjacentPolynomial (s.character.symm χ)
    (if m = n then classFourier (adjacentUpperWeight n) χ
     else classFourier (adjacentLowerWeight n) χ) =
      s.psi (-(S.coeff (m + 1))) *
        ((m : ℂ) * ∑ P ∈ primes (ZMod 3) m, s.psi ((S * P.reverse).coeff (m + 1))) := by
  classical
  let S := X * adjacentPolynomial (s.character.symm χ)
  let encode : AdjacentVectors n → TernaryPoly := fun x => X ^ m + adjacentPolynomial x
  let support := (Finset.univ : Finset (AdjacentVectors n)).filter
    (fun x => (adjacentPolynomial x).coeff m = 0 ∧ Irreducible (encode x))
  have hinj : Function.Injective encode := fun _ _ h =>
    Polynomial.injective_ofFn n (add_left_cancel h)
  have hmn : m ≤ n := by omega
  have htop (x : AdjacentVectors n) (h : m = n) : (adjacentPolynomial x).coeff m = 0 := by
    simp [adjacentPolynomial, h]
  have hd (x : AdjacentVectors n) (hx : x ∈ support) : (encode x).natDegree = m := by
    have hz := (Finset.mem_filter.mp hx).2.1
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      have hni : n ≤ i := by omega
      have hne : i ≠ m := by omega
      simp [encode, adjacentPolynomial, hni, hne, coeff_X_pow]
    · simp [encode, hz]
  have hmonic (x : AdjacentVectors n) (hx : x ∈ support) : (encode x).Monic := by
    have hz := (Finset.mem_filter.mp hx).2.1
    simp [Monic, leadingCoeff, hd x hx, encode, hz]
  have himage : support.image encode = primes (ZMod 3) m := by
    ext P
    constructor
    · rintro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact ArithmeticEuler.mem_primes_iff.mpr
        ⟨hmonic x hx, hd x hx, (Finset.mem_filter.mp hx).2.2⟩
    · intro hP
      obtain ⟨hPm, hPd, hPi⟩ := ArithmeticEuler.mem_primes_iff.mp hP
      have hc : P.coeff m = 1 := by simpa [Monic, leadingCoeff, hPd] using hPm
      have hsub : (P - X ^ m).natDegree < n := by
        by_cases he : m = n
        · have hle : (P - X ^ m).natDegree ≤ n := by
            apply (natDegree_sub_le _ _).trans
            simp [hPd, he]
          by_contra! hge
          have hdeg : (P - X ^ m).natDegree = m := by omega
          have hz : P - X ^ m = 0 := by
            apply leadingCoeff_eq_zero.mp
            simp [leadingCoeff, hdeg, hc]
          rw [hz, natDegree_zero] at hge
          omega
        · apply (natDegree_sub_le _ _).trans_lt
          simp [hPd, show m < n by omega]
      let x := Polynomial.toFn n (P - X ^ m)
      have hx : adjacentPolynomial x = P - X ^ m :=
        ofFn_comp_toFn_eq_id_of_natDegree_lt hsub
      have henc : encode x = P := by dsimp [encode]; rw [hx]; abel
      refine Finset.mem_image.mpr ⟨x, ?_, henc⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx, hc], henc.symm ▸ hPi⟩
  have hweight (x : AdjacentVectors n) :
      (if m = n then adjacentUpperWeight n x else adjacentLowerWeight n x) =
        if x ∈ support then (m : ℝ) else 0 := by
    by_cases he : m = n
    · subst m
      simp [support, htop x rfl, adjacentUpperWeight, irrWeight, encode]
    · have hh : m = n - 1 := hm.resolve_left he
      simp [show n - 1 ≠ n by omega, support, adjacentLowerWeight, irrWeight, encode, hh, ite_and]
  change _ = s.psi (-(S.coeff (m + 1))) * _
  calc
    _ = ∑ x : AdjacentVectors n, ((if m = n then adjacentUpperWeight n x else adjacentLowerWeight n x) : ℝ) * χ x := by
      by_cases he : m = n <;> simp [he, classFourier]
    _ = ∑ x ∈ support, (m : ℂ) * χ x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      rw [hweight]
      have hmem : x ∈ support ↔
          (adjacentPolynomial x).coeff m = 0 ∧ Irreducible (encode x) := by simp [support]
      by_cases hx : x ∈ support
      · rw [ite_eq_left hx, ite_eq_left (hmem.mp hx), Complex.ofReal_natCast]
      · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hmem.mpr h)), Complex.ofReal_zero, zero_mul]
    _ = ∑ x ∈ support,
        s.psi (-(S.coeff (m + 1))) * ((m : ℂ) * s.psi ((S * (encode x).reverse).coeff (m + 1))) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hcoeff (i : Fin n) : x i = if i.val < m then (encode x).coeff i.val else 0 := by
        by_cases hi : i.val < m
        · have hne : i.val ≠ m := by omega
          simp [hi, encode, adjacentPolynomial, coeff_X_pow, hne]
        · have hie : i.val = m := by omega
          have hz := (Finset.mem_filter.mp hx).2.1
          simpa [← hie, adjacentPolynomial] using hz
      have hp := adjacent_prime_shifted_phase hmn (s.character.symm χ) x
        (encode x) (hmonic x hx) (hd x hx) hcoeff
      change (S * (encode x).reverse).coeff (m + 1) - S.coeff (m + 1) = _ at hp
      rw [← s.character.apply_symm_apply χ, s.character_apply, ← hp, sub_eq_neg_add,
        AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← himage, Finset.sum_image hinj.injOn]

#print axioms adjacent_fourier_prime_sum

end AdjacentDegreeExceptionalSet.Exceptional
