/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- The factor from reciprocally indexed top digits is supported at the zero digit vector. -/
theorem reciprocal_top_average {ell : ℕ} (x : Fin ell → ZMod 3) (phase : ℂ) :
    (∑ χ : AddChar (Fin ell → ZMod 3) ℂ, phase * χ x) /
        (Fintype.card (Fin ell → ZMod 3) : ℂ) =
      if x = 0 then phase else 0 := by
  classical
  have hcard : (Fintype.card (Fin ell → ZMod 3) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : Fin ell → ZMod 3)⟩).ne'
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  split_ifs <;> simp [hcard]

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_top_average

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- After the full-degree principal multiplier cuts its ball to the center,
the lower-degree principal multiplier is evaluated only at that center. -/
theorem reciprocal_fourier_ball_sum {J : Type*} [Fintype J] [DecidableEq J]
    (center : J) (low phase : J → ℂ) (high : ℂ) :
    (∑ j : J, low j * (if j = center then high else 0) * phase j) =
      low center * high * phase center := by
  classical
  simp [mul_ite, ite_mul]

/-- An inverse Fourier coefficient with one common support point per ball.
The complex numbers `ramanujan` are the finite numerator sums before CRT. -/
theorem reciprocal_fourier_main_coefficient
    {M A J : Type*} [Fintype M] [Fintype A] [Fintype J] [DecidableEq J]
    (center : M → A → J) (low phase : M → A → J → ℂ)
    (high : M → A → ℂ) (scale ramanujan : M → ℂ) (normalization : ℂ)
    (h : ∀ m : M, (∑ a : A, low m a (center m a) * high m a *
        phase m a (center m a)) = scale m * ramanujan m) :
    (∑ m : M, ∑ a : A, ∑ j : J,
      low m a j * (if j = center m a then high m a else 0) * phase m a j) /
      normalization =
    (∑ m : M, scale m * ramanujan m) / normalization := by
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  simpa only [reciprocal_fourier_ball_sum] using h m

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_fourier_ball_sum
#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_fourier_main_coefficient

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- Orthogonality for the actual reciprocal phase on top-digit vectors. -/
theorem reciprocal_digit_average {ell : ℕ} (beta : Fin ell → ZMod 3)
    (psi : AddChar (ZMod 3) ℂ) (hinj : Function.Injective psi) (phase : ℂ) :
    (∑ digits : Fin ell → ZMod 3, phase * psi (∑ i, beta i * digits i)) /
      (Fintype.card (Fin ell → ZMod 3) : ℂ) =
    if beta = 0 then phase else 0 := by
  classical
  let f : (Fin ell → ZMod 3) →+ ZMod 3 :=
    { toFun := fun x => ∑ i, beta i * x i
      map_zero' := by simp
      map_add' := fun x y => by
        simp [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  let chi := psi.compAddMonoidHom f
  have hchi : chi = 0 ↔ beta = 0 := by
    constructor
    · intro h
      funext i
      have he := congrArg (fun c : AddChar (Fin ell → ZMod 3) ℂ =>
        c (fun j => if j = i then 1 else 0)) h
      have hb : psi (beta i) = psi 0 := by
        simpa [chi, f, mul_ite] using he
      exact hinj hb
    · intro h
      subst beta
      ext x
      simp [chi, f]
  have hcard : (Fintype.card (Fin ell → ZMod 3) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  change (∑ x, phase * chi x) / _ = _
  rw [← Finset.mul_sum, AddChar.sum_eq_ite]
  simp only [hchi]
  split_ifs <;> simp [hcard]

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reciprocal_digit_average
