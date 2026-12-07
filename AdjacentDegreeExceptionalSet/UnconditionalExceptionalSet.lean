/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentConditionalEndpoint
public import AdjacentDegreeExceptionalSet.Moments.UnconditionalMomentsClosure

@[expose] public section

open AdjacentDegreeExceptionalSet.Exceptional

namespace AdjacentDegreeExceptionalSet.FinalClosure

theorem adjacent_of_genericClosureDomain (hDomAll : GenericClosureDomainHyp) :
    ExceptionalSetBound :=
  adjacent_of_weilHayesF3Le (weilHayesF3Le_of_genericClosureDomain hDomAll)

end AdjacentDegreeExceptionalSet.FinalClosure

namespace AdjacentDegreeExceptionalSet.Unconditional

open AdjacentDegreeExceptionalSet.FinalClosure

theorem unconditional_exceptionalSetBound : ExceptionalSetBound :=
  adjacent_of_genericClosureDomain genericClosureDomainHyp_proved

end AdjacentDegreeExceptionalSet.Unconditional

#print axioms AdjacentDegreeExceptionalSet.FinalClosure.adjacent_of_genericClosureDomain
#print axioms AdjacentDegreeExceptionalSet.Unconditional.unconditional_exceptionalSetBound
