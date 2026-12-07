/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentPrimeWeights

@[expose] public section

open scoped BigOperators
open Polynomial
open AdjacentDegreeExceptionalSet.Ternary

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem conv_eq_wpc {n : ℕ} (hn : 2 ≤ n) (F : TernaryPoly)
    (hF : F ∈ monics (ZMod 3) n) :
    additiveConvolution (adjacentUpperWeight n) (adjacentLowerWeight n) (adjacentTarget n F) =
      weightedPrimeCount n F := by
  classical
  let d := n - 1
  let encode : AdjacentVectors n → TernaryPoly := fun x => X ^ d + adjacentPolynomial x
  let support := (Finset.univ : Finset (AdjacentVectors n)).filter
    (fun x => (adjacentPolynomial x).coeff d = 0)
  have hinj : Function.Injective encode := fun _ _ h =>
    Polynomial.injective_ofFn n (add_left_cancel h)
  have hdegree (P : TernaryPoly) (hP : P ∈ monics (ZMod 3) d) :
      (P - X ^ d).natDegree < n := by
    obtain ⟨_, hPdeg⟩ := ArithmeticEuler.mem_monics_iff.mp hP
    exact (natDegree_sub_le _ _).trans_lt (by rw [hPdeg, natDegree_X_pow, max_self]; omega)
  have hsupport : support.image encode = monics (ZMod 3) d := by
    ext P
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      have htop : (adjacentPolynomial x).coeff d = 0 := (Finset.mem_filter.mp hx).2
      have hcoeff : (encode x).coeff d = 1 := by simp [encode, htop]
      have hdeg : (encode x).natDegree = d := by
        apply natDegree_eq_of_le_of_coeff_ne_zero
        · apply natDegree_le_iff_coeff_eq_zero.mpr
          intro i hi
          have hin : n ≤ i := by dsimp [d] at hi; omega
          have hne : i ≠ d := by omega
          simp [encode, adjacentPolynomial, hin, hne, coeff_X_pow]
        · simp [hcoeff]
      exact ArithmeticEuler.mem_monics_iff.mpr
        ⟨by simpa [Monic, leadingCoeff, hdeg] using hcoeff, hdeg⟩
    · intro hP
      obtain ⟨hm, hd⟩ := ArithmeticEuler.mem_monics_iff.mp hP
      let x := Polynomial.toFn n (P - X ^ d)
      have hx : adjacentPolynomial x = P - X ^ d :=
        ofFn_comp_toFn_eq_id_of_natDegree_lt (hdegree P hP)
      have htop : (P - X ^ d).coeff d = 0 := by
        have hc : P.coeff d = 1 := by simpa [Monic, leadingCoeff, hd] using hm
        simp [hc]
      exact Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.symm ▸ htop⟩,
          by dsimp [encode]; rw [hx]; abel⟩
  have ht : adjacentPolynomial (adjacentTarget n F) = F - X ^ n - X ^ d := by
    obtain ⟨hm, hd⟩ := ArithmeticEuler.mem_monics_iff.mp hF
    change ofFn n (toFn n (F - X ^ n - X ^ d)) = _
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    have hc : F.coeff n = 1 := by simpa [Monic, leadingCoeff, hd] using hm
    have hsub : (F - X ^ n).natDegree < n := by
      have hle : (F - X ^ n).natDegree ≤ n :=
        (natDegree_sub_le _ _).trans (by rw [hd, natDegree_X_pow, max_self])
      have hne : (F - X ^ n).natDegree ≠ n := by
        intro h
        have hcoeff : (F - X ^ n).coeff n = 0 := by simp [hc]
        have hz : F - X ^ n = 0 := by
          apply leadingCoeff_eq_zero.mp
          simpa [leadingCoeff, h] using hcoeff
        simp [hz] at h
        omega
      omega
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt hsub (by rw [natDegree_X_pow]; omega))
  have hupper (x : AdjacentVectors n) :
      adjacentUpperWeight n (adjacentTarget n F - x) =
        (irrWeight (ZMod 3) n (F - encode x) : ℝ) := by
    have hpoly : X ^ n + adjacentPolynomial (adjacentTarget n F - x) = F - encode x := by
      change X ^ n + ofFn n (adjacentTarget n F - x) = _
      rw [map_sub]
      change X ^ n + (adjacentPolynomial (adjacentTarget n F) - adjacentPolynomial x) = _
      rw [ht]
      dsimp [encode]
      abel
    simp only [adjacentUpperWeight, hpoly]
  let swap : AdjacentVectors n ≃ AdjacentVectors n :=
    { toFun := fun x => adjacentTarget n F - x
      invFun := fun x => adjacentTarget n F - x
      left_inv := fun x => sub_sub_cancel _ _
      right_inv := fun x => sub_sub_cancel _ _ }
  calc
    _ = ∑ x : AdjacentVectors n, adjacentUpperWeight n (adjacentTarget n F - x) * adjacentLowerWeight n x := by
      unfold additiveConvolution
      apply Fintype.sum_equiv swap
      intro x
      simp [swap]
    _ = ∑ x ∈ support,
        (irrWeight (ZMod 3) (n - 1) (encode x) : ℝ) *
          (irrWeight (ZMod 3) n (F - encode x) : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      rw [hupper]
      by_cases h : (adjacentPolynomial x).coeff d = 0
      · simpa [adjacentLowerWeight, encode, d, h] using
          mul_comm (irrWeight (ZMod 3) n (F - encode x) : ℝ)
            (irrWeight (ZMod 3) (n - 1) (encode x) : ℝ)
      · have h' : (adjacentPolynomial x).coeff (n - 1) ≠ 0 := h
        simp [adjacentLowerWeight, h, h']
    _ = weightedPrimeCount n F := by
      symm
      unfold weightedPrimeCount
      rw [Nat.cast_sum]
      change (∑ P ∈ monics (ZMod 3) d,
        ((irrWeight (ZMod 3) d P * irrWeight (ZMod 3) n (F - P) : ℕ) : ℝ)) = _
      rw [← hsupport, Finset.sum_image hinj.injOn]
      simp only [Nat.cast_mul, d]

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.conv_eq_wpc
