/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentMainVarianceFromSpectrum
public import AdjacentDegreeExceptionalSet.PrincipalSpectrumConstruction

@[expose] public section

open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem mainVariance : WeilHayesF3Le → ExceptionalMainVariance :=
  mainVariance_of_principal_spectrum adjacent_step1_principal_support

theorem adjacent_of_weilHayesF3Le (weil : WeilHayesF3Le) : ExceptionalSetBound :=
  exceptionalSqrt_of_mainVariance (mainVariance weil)

#print axioms mainVariance
#print axioms adjacent_of_weilHayesF3Le

end AdjacentDegreeExceptionalSet.Exceptional
