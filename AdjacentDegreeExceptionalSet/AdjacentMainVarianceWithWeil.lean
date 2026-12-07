/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentPhysicalErrorTransfer
public import AdjacentDegreeExceptionalSet.AdjacentSpecifiedBallErrorLe

@[expose] public section

open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem mainVariance_of_principal_and_prime_sum
    (weil : WeilHayesF3Le)
    (principal : ∀ n, 180 ≤ n → Nonempty (AdjacentPrincipalSpectrum n))
    (primeSum : ∀ n, 180 ≤ n → ∀ s : AdjacentPrincipalSpectrum n,
      AdjacentFourierPrimeSumIdentity s) : ExceptionalMainVariance :=
  mainVariance_of_principal_fourier_errors principal
    (fun n hn s => adjacent_physical_fourier_errors_of_prime_sum hn s
      (adjacent_specified_ball_error_le weil) (primeSum n hn s))

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.mainVariance_of_principal_and_prime_sum
