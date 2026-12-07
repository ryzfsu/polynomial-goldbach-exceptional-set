/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.Core.CenteredParseval
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open AdjacentDegreeExceptionalSet.Ternary

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

def additiveConvolution (a b : G → ℝ) (x : G) : ℝ :=
  ∑ y : G, a y * b (x - y)

theorem fourier_convolution (a b : G → ℝ) (χ : AddChar G ℂ) :
    classFourier (additiveConvolution a b) χ =
      classFourier a χ * classFourier b χ := by
  classical
  unfold classFourier additiveConvolution
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  calc
    _ = ∑ z : G, (a y : ℂ) * (b z : ℂ) * χ (z + y) := by
      let shift : G ≃ G := (Equiv.addRight y).symm
      exact Fintype.sum_equiv shift
        (fun x => (a y : ℂ) * (b (x-y) : ℂ) * χ x)
        (fun z => (a y : ℂ) * (b z : ℂ) * χ (z+y))
        (fun x => by simp [shift, sub_eq_add_neg])
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [χ.map_add_eq_mul]
      ring

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.fourier_convolution
