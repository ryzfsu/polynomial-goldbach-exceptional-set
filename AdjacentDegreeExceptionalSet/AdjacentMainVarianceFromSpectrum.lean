/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentMainVarianceWithWeil
public import AdjacentDegreeExceptionalSet.AdjacentFourierPrimeSum

@[expose] public section

open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem mainVariance_of_principal_spectrum
    (principal : ∀ n, 180 ≤ n → Nonempty (AdjacentPrincipalSpectrum n))
    (weil : WeilHayesF3Le) : ExceptionalMainVariance :=
  mainVariance_of_principal_and_prime_sum weil principal
    (fun _ hn s χ m hm => adjacent_fourier_prime_sum (by omega) s χ m hm)

#print axioms mainVariance_of_principal_spectrum

end AdjacentDegreeExceptionalSet.Exceptional
