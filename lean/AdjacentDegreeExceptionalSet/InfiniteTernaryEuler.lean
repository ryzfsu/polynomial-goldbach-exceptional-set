/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.TernaryEuler

@[expose] public section

open scoped BigOperators Topology
open Filter Polynomial AdjacentDegreeExceptionalSet AdjacentDegreeExceptionalSet.ArithmeticEuler

namespace AdjacentDegreeExceptionalSet.EulerProduct
noncomputable section
open Classical

theorem degreeEulerProduct_converges (F : TernaryPoly) (hF : F ≠ 0) :
    ∃ S : ℝ, (135 / 512 : ℝ) ≤ S ∧
      Tendsto (degreeEulerProduct F) atTop (𝓝 S) := by
  let N := F.natDegree
  let f (B : ℕ) := degreeEulerProduct F (B + N)
  have hstep (B : ℕ) : f (B + 1) ≤ f B := by
    have he : B + 1 + N = (B + N) + 1 := by omega
    change degreeEulerProduct F (B + 1 + N) ≤ degreeEulerProduct F (B + N)
    rw [he]
    have hprod : degreeEulerProduct F (B + N + 1) =
        degreeEulerProduct F (B + N) * primeLayerProduct F (B + N + 2) := by
      simp only [degreeEulerProduct, Finset.prod_range_succ, mul_assoc]
    rw [hprod]
    have hle : primeLayerProduct F (B + N + 2) ≤ 1 := by
      calc
        primeLayerProduct F (B + N + 2) ≤ ∏ _P ∈ primes (ZMod 3) (B + N + 2), (1 : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro P hP
            have hd := (ArithmeticEuler.mem_primes_iff.mp hP).2.1
            have hnd : ¬ P ∣ F := fun hp => by
              have hh := natDegree_le_of_dvd hp hF
              dsimp [N] at hd
              omega
            rw [primeIncrement, ite_eq_right hnd, hd]
            have hx : (3 : ℝ)^1 ≤ (3 : ℝ)^(B + N + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hp : (1 : ℝ) ≤ (3 : ℝ)^(B + N + 2) - 1 := by norm_num at hx; linarith
            have hi := inv_le_one_of_one_le₀ hp
            have hs := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 3^(B + N + 2) - 1)) hi 2
            unfold primeLoss
            simpa only [sub_eq_add_neg, one_pow] using sub_nonneg.mpr hs
          · intro P hP
            have hd := (ArithmeticEuler.mem_primes_iff.mp hP).2.1
            have hnd : ¬ P ∣ F := fun hp => by
              have hh := natDegree_le_of_dvd hp hF
              dsimp [N] at hd
              omega
            rw [primeIncrement, ite_eq_right hnd]
            have hv : 0 ≤ primeLoss P.natDegree := by unfold primeLoss; positivity
            linarith
        _ = 1 := Finset.prod_const_one
    exact mul_le_of_le_one_right (by linarith [degreeEulerProduct_lower F (B + N)]) hle
  have ha : Antitone f := antitone_nat_of_succ_le hstep
  have hb : BddBelow (Set.range f) := ⟨135 / 512, by
    rintro _ ⟨B, rfl⟩
    exact degreeEulerProduct_lower F _⟩
  let S := ⨅ B, f B
  have ht : Tendsto f atTop (𝓝 S) := tendsto_atTop_ciInf ha hb
  have hS : (135 / 512 : ℝ) ≤ S :=
    ge_of_tendsto' ht (fun B => degreeEulerProduct_lower F (B + N))
  refine ⟨S, hS, ?_⟩
  have hsub : Tendsto (fun B : ℕ => B - N) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun K => ⟨K + N, fun B hB => by omega⟩)
  apply (ht.comp hsub).congr'
  filter_upwards [eventually_ge_atTop N] with B hB
  change degreeEulerProduct F (B - N + N) = degreeEulerProduct F B
  rw [Nat.sub_add_cancel hB]

#print axioms degreeEulerProduct_converges

end
end AdjacentDegreeExceptionalSet.EulerProduct
