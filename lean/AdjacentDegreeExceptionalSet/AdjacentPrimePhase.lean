/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentSpectrumDef

@[expose] public section

open scoped BigOperators
open Polynomial

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem adjacent_prime_shifted_phase {n m : ℕ} (hmn : m ≤ n) (s x : AdjacentVectors n)
    (P : TernaryPoly) (hP : P.Monic) (hd : P.natDegree = m)
    (hx : ∀ i : Fin n, x i = if i.val < m then P.coeff i.val else 0) :
    ((X * adjacentPolynomial s) * P.reverse).coeff (m + 1) -
      (X * adjacentPolynomial s).coeff (m + 1) = ∑ i, s i * x i := by
  classical
  rw [show m + 1 = m + (1 : ℕ) by rfl, ← pow_one (X : TernaryPoly)]
  rw [reciprocal_ball_top_coefficient P (adjacentPolynomial s) 1 m hP,
    coeff_X_pow_mul, add_sub_cancel_left]
  let e : Fin m ↪ Fin n := ⟨fun i => ⟨i, i.isLt.trans_le hmn⟩,
    fun i j h => Fin.ext (congrArg (fun a : Fin n => a.val) h)⟩
  have hfilter : (∑ i : Fin n, s i * x i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), s i * x i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < m
    · simp [hi]
    · simp [hi, hx i]
  rw [hfilter]
  apply Finset.sum_bij (fun i _ => e ⟨m - (i.val + 1), by omega⟩)
  · intro i _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change m - (i.val + 1) < m
    omega
  · intro i _ j _ h
    apply Fin.ext
    have he := congrArg Fin.val h
    change m - (i.val + 1) = m - (j.val + 1) at he
    omega
  · intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    refine ⟨⟨m - (b.val + 1), by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    change m - (m - (b.val + 1) + 1) = b.val
    omega
  · intro i _
    have hi : m - (i.val + 1) < m := by omega
    have hc := hx (e ⟨m - (i.val + 1), hi⟩)
    change x (e _) = (if m - (i.val + 1) < m then _ else _) at hc
    rw [hc, ite_eq_left hi, coeff_reverse, hd, revAt_le (by omega)]
    simp [adjacentPolynomial, e, hi.trans_le hmn]
    <;> rfl

#print axioms adjacent_prime_shifted_phase

end AdjacentDegreeExceptionalSet.Exceptional
