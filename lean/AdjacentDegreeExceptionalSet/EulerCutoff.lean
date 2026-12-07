/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.InfiniteTernaryEuler

@[expose] public section

open scoped BigOperators Topology
open Filter Polynomial AdjacentDegreeExceptionalSet AdjacentDegreeExceptionalSet.ArithmeticEuler

namespace AdjacentDegreeExceptionalSet.EulerProduct
noncomputable section
open Classical

def primesThrough (B : ℕ) : Finset TernaryPoly :=
  (Finset.range (B + 1)).biUnion (primes (ZMod 3))

theorem mem_primesThrough (P : TernaryPoly) (B : ℕ) :
    P ∈ primesThrough B ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ B := by
  rw [primesThrough, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨hm, he, hi⟩ := ArithmeticEuler.mem_primes_iff.mp hp
    exact ⟨hm, hi, by rw [he]; simpa using hd⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨P.natDegree, Finset.mem_range.mpr (Nat.lt_succ_of_le hd),
      ArithmeticEuler.mem_primes_iff.mpr ⟨hm, rfl, hi⟩⟩

theorem primesThrough_product_eq (F : TernaryPoly) (B : ℕ) :
    (∏ P ∈ primesThrough (B + 1), (1 + primeIncrement F P)) =
      degreeEulerProduct F B := by
  have hdis (i j : ℕ) (hij : i ≠ j) :
      Disjoint (primes (ZMod 3) i) (primes (ZMod 3) j) := by
    apply Finset.disjoint_left.mpr
    intro P hi hj
    exact hij ((ArithmeticEuler.mem_primes_iff.mp hi).2.1.symm.trans
      (ArithmeticEuler.mem_primes_iff.mp hj).2.1)
  rw [primesThrough, Finset.prod_biUnion (fun {_} _ {_} _ hij => hdis _ _ hij)]
  change (∏ d ∈ Finset.range (B + 2), primeLayerProduct F d) = _
  have hzero : primeLayerProduct F 0 = 1 := by
    have hEmpty : primes (ZMod 3) 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro P hP
      obtain ⟨_, hd, hi⟩ := ArithmeticEuler.mem_primes_iff.mp hP
      exact (Nat.ne_of_gt (irreducible_natDegree_pos hi)) hd
    simp [primeLayerProduct, hEmpty]
  induction B with
  | zero => simp [degreeEulerProduct, Finset.prod_range_succ, hzero]
  | succ B ih =>
      rw [show B + 1 + 2 = (B + 2) + 1 by omega, Finset.prod_range_succ, ih]
      simp [degreeEulerProduct, Finset.prod_range_succ, mul_assoc]

theorem primesThrough_product_lower (F : TernaryPoly) (B : ℕ) :
    (135 / 512 : ℝ) ≤ ∏ P ∈ primesThrough B, (1 + primeIncrement F P) := by
  cases B with
  | zero =>
      have hEmpty : primesThrough 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro P hP
        obtain ⟨_, hi, hd⟩ := (mem_primesThrough P 0).mp hP
        exact (Nat.not_lt_of_ge hd) (irreducible_natDegree_pos hi)
      rw [hEmpty, Finset.prod_empty]
      norm_num
  | succ B =>
      rw [primesThrough_product_eq F B]
      exact degreeEulerProduct_lower F B

theorem primesThrough_product_converges (F : TernaryPoly) (hF : F ≠ 0) :
    ∃ S : ℝ, (135 / 512 : ℝ) ≤ S ∧
      Tendsto (fun B => ∏ P ∈ primesThrough B, (1 + primeIncrement F P)) atTop (𝓝 S) := by
  obtain ⟨S, hS, ht⟩ := degreeEulerProduct_converges F hF
  refine ⟨S, hS, ?_⟩
  have hsub : Tendsto (fun B : ℕ => B - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun K => ⟨K + 1, fun B hB => by omega⟩)
  apply (ht.comp hsub).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with B hB
  change degreeEulerProduct F (B - 1) = ∏ P ∈ primesThrough B, (1 + primeIncrement F P)
  rw [← primesThrough_product_eq F (B - 1), Nat.sub_add_cancel hB]

#print axioms primesThrough_product_lower
#print axioms primesThrough_product_converges

end
end AdjacentDegreeExceptionalSet.EulerProduct
