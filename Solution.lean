/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.UnconditionalExceptionalSet

public section

namespace AdjacentDegreeExceptionalSet

/--
For each natural number n ≥ 2, let E(n) be the number of monic
polynomials F of degree n over F₃ for which no ordered pair of monic
irreducible polynomials of degrees n − 1 and n, respectively, sums to F.
Then E(n) ≤ min(3^n, 3^90 n³ √(3^n)).
-/
theorem exceptional_set_sqrt_bound : Exceptional.ExceptionalSetBound :=
  AdjacentDegreeExceptionalSet.Unconditional.unconditional_exceptionalSetBound

end AdjacentDegreeExceptionalSet

namespace AdjacentDegreeExceptionalSet.MomentBounds

/--
Let M be any monic polynomial over F₃, let ℓ be any natural number,
and let χ be any nontrivial complex-valued character of the product
of the unit group of F₃[t]/(M) and the group of truncated leading
coefficients 1 + u F₃[u]/(u^(ℓ+1)). There exists a finite list of complex
numbers α of length at most deg M + ℓ − 1, with natural-number
subtraction, such that each |α| is at most √3. For every natural number
n, including zero, the coefficient of z^n in the product of (1 − αz)
over the list is the sum of the extended character values over all
monic polynomials P of degree n. The value is zero if the class of P
modulo M is a nonunit. Otherwise it is χ evaluated on that class and
the truncation modulo u^(ℓ+1) of u^n P(1/u).
-/
theorem weilHayes_moment_bound : HayesCharacterEstimates.WeilHayesF3Le :=
  AdjacentDegreeExceptionalSet.Unconditional.unconditional_weilHayesF3Le

end AdjacentDegreeExceptionalSet.MomentBounds

namespace AdjacentDegreeExceptionalSet.SingularSeries

alias explicitTail := AdjacentDegreeExceptionalSet.EulerProduct.explicitTail

alias finiteDegreeTail := AdjacentDegreeExceptionalSet.EulerProduct.finiteDegreeTail

alias primesThrough_product_lower := AdjacentDegreeExceptionalSet.EulerProduct.primesThrough_product_lower

end AdjacentDegreeExceptionalSet.SingularSeries

namespace AdjacentDegreeExceptionalSet.Exceptional

/-- The singular series truncated at a finite degree. -/
noncomputable abbrev truncatedSingularSeries := AdjacentDegreeExceptionalSet.Exceptional.adjacentTruncatedSeries

alias fourier_weighted_prime_sum := AdjacentDegreeExceptionalSet.Exceptional.adjacent_fourier_prime_sum

alias reduced_numerator_ramanujan_sum := AdjacentDegreeExceptionalSet.Exceptional.adjacent_numerators_ramanujan_sum

alias exceptionalSqrt_of_weilHayes_bound := AdjacentDegreeExceptionalSet.Exceptional.adjacent_of_weilHayesF3Le

alias fourier_error_on_rational_ball_le := AdjacentDegreeExceptionalSet.Exceptional.adjacent_specified_ball_error_le

alias exists_principal_spectrum := AdjacentDegreeExceptionalSet.Exceptional.adjacent_step1_principal_support

alias principal_inverse_eq_complex_series := AdjacentDegreeExceptionalSet.Exceptional.adjacent_step2_complex_inverse_eq

alias fourier_principal_term_eq := AdjacentDegreeExceptionalSet.Exceptional.adjacent_step2_main_fourier

alias truncated_singular_series_lower := AdjacentDegreeExceptionalSet.Exceptional.adjacent_step2_truncated_series_lower

alias variance_bound_of_fourier_errors := AdjacentDegreeExceptionalSet.Exceptional.adjacent_step3_bessel_transfer

alias upper_principal_spectrum_mass_le := AdjacentDegreeExceptionalSet.Exceptional.adjacent_step3_upper_mass

alias variance_constants_le := AdjacentDegreeExceptionalSet.Exceptional.adjacent_variance_arithmetic

end AdjacentDegreeExceptionalSet.Exceptional
