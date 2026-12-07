/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open Polynomial

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- The leading coefficient functional on a polynomial residue field detects
every nonzero multiplier. The witness is a single monomial. -/
theorem top_coefficient_detects_multiplier {K : Type*} [Field K]
    {M B : K[X]} (hM : M.Monic) (hB : B ≠ 0) (hdegree : B.natDegree < M.natDegree) :
    ∃ C : K[X], C.natDegree < M.natDegree ∧
      ((B * C) %ₘ M).coeff (M.natDegree - 1) ≠ 0 := by
  let e := M.natDegree - 1 - B.natDegree
  have he : e + B.natDegree = M.natDegree - 1 := by dsimp [e]; omega
  have hdeg : (B * X ^ e).natDegree = M.natDegree - 1 := by
    rw [natDegree_mul hB (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    omega
  refine ⟨X ^ e, ?_, ?_⟩
  · rw [natDegree_X_pow]
    omega
  · rw [(modByMonic_eq_self_iff hM).mpr ?_]
    rw [← hdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (mul_ne_zero hB (pow_ne_zero _ X_ne_zero))
    rw [degree_eq_natDegree (mul_ne_zero hB (pow_ne_zero _ X_ne_zero)),
      degree_eq_natDegree hM.ne_zero]
    exact_mod_cast (show (B * X ^ e).natDegree < M.natDegree by omega)

end AdjacentDegreeExceptionalSet.Exceptional


open Polynomial

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem top_coefficient_surjective {K : Type*} [Field K]
    {M B : K[X]} (hM : M.Monic) (hB : B ≠ 0) (hdegree : B.natDegree < M.natDegree) :
    Function.Surjective (fun C : K[X] => ((B * C) %ₘ M).coeff (M.natDegree - 1)) := by
  obtain ⟨C, _, hC⟩ := top_coefficient_detects_multiplier hM hB hdegree
  intro x
  let a := x / ((B * C) %ₘ M).coeff (M.natDegree - 1)
  refine ⟨Polynomial.C a * C, ?_⟩
  dsimp only
  rw [show B * (Polynomial.C a * C) = Polynomial.C a * (B * C) by ring,
    ← smul_eq_C_mul, smul_modByMonic, coeff_smul, smul_eq_mul]
  exact div_mul_cancel₀ x hC

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.top_coefficient_surjective

namespace AdjacentDegreeExceptionalSet.Exceptional

open Polynomial

theorem residue_phase_nonprincipal {K : Type*} [Field K]
    {M B : K[X]} (hM : M.Monic) (hB : B ≠ 0) (hdegree : B.natDegree < M.natDegree)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    ∃ C : K[X], ψ (((B * C) %ₘ M).coeff (M.natDegree - 1)) ≠ 1 := by
  by_contra! h
  apply hψ
  ext x
  obtain ⟨C, hC⟩ := top_coefficient_surjective hM hB hdegree x
  rw [← hC]
  simpa using h C

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.residue_phase_nonprincipal

namespace AdjacentDegreeExceptionalSet.Exceptional
open Polynomial

noncomputable def residueCoeff {K : Type*} [Field K] (M B : K[X]) (hM : M.Monic) :
    (K[X] ⧸ Ideal.span ({M} : Set K[X])) →+ K :=
  QuotientAddGroup.lift (Ideal.span ({M} : Set K[X])).toAddSubgroup
    { toFun := fun C => ((B * C) %ₘ M).coeff (M.natDegree - 1)
      map_zero' := by simp
      map_add' := fun x y => by rw [mul_add, add_modByMonic, coeff_add] }
    (by
      intro C hC
      change ((B * C) %ₘ M).coeff (M.natDegree - 1) = 0
      rw [(modByMonic_eq_zero_iff_dvd hM).mpr
        (dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp hC) _), coeff_zero])

theorem quotient_phase_principal_iff {K : Type*} [Field K] (M B : K[X])
    (hM : M.Monic) (hpos : 0 < M.natDegree) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    ψ.compAddMonoidHom (residueCoeff M B hM) = 1 ↔ M ∣ B := by
  constructor
  · intro h
    by_contra hb
    let B' := B %ₘ M
    have hB' : B' ≠ 0 := fun hz => hb ((modByMonic_eq_zero_iff_dvd hM).mp hz)
    have hd : B'.natDegree < M.natDegree :=
      natDegree_modByMonic_lt _ hM (fun he => by simp [he] at hpos)
    obtain ⟨C, hC⟩ := residue_phase_nonprincipal hM hB' hd ψ hψ
    have he := congrArg (fun χ : AddChar (K[X] ⧸ Ideal.span ({M} : Set K[X])) ℂ =>
      χ (Ideal.Quotient.mk _ C)) h
    change ψ (((B * C) %ₘ M).coeff (M.natDegree - 1)) = 1 at he
    have hm : M ∣ B * C - B' * C := by
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left
        (by simpa [B', neg_sub] using dvd_neg.mpr (dvd_modByMonic_sub B M)) _
    rw [modByMonic_eq_of_dvd_sub hM hm] at he
    exact hC he
  · intro hb
    ext x
    obtain ⟨C, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ψ (((B * C) %ₘ M).coeff (M.natDegree - 1)) = 1
    rw [(modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_of_dvd_left hb _),
      coeff_zero, AddChar.map_zero_eq_one]

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.quotient_phase_principal_iff
