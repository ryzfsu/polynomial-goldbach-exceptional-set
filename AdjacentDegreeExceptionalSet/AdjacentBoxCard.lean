/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.Moments.BoxProjection
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

open Polynomial
open AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem adjacent_box_card_le {G : Poly (ZMod 3)} (hG : G.Monic) (ell : ℕ)
    [Fintype (BoxClass (ZMod 3) G ell)] :
    Fintype.card (BoxClass (ZMod 3) G ell) ≤ 3 ^ (G.natDegree + ell) := by
  let e : Residue (ZMod 3) G ≃ (Fin G.natDegree → ZMod 3) :=
    (AdjoinRoot.powerBasisAux hG.ne_zero).equivFun.toEquiv
  letI : Finite (Residue (ZMod 3) G) := Finite.of_injective e e.injective
  let eTop : Truncated (ZMod 3) ell ≃ (Fin (ell + 1) → ZMod 3) := by
    change AdjoinRoot ((X : (ZMod 3)[X]) ^ (ell + 1)) ≃ _
    simpa only [natDegree_X_pow] using
      (AdjoinRoot.powerBasisAux' (monic_X_pow (R := ZMod 3) (ell + 1))).equivFun.toEquiv
  letI : Finite (Truncated (ZMod 3) ell) := Finite.of_injective eTop eTop.injective
  letI : Finite (Top (ZMod 3) ell) := Finite.of_injective
    (fun u : Top (ZMod 3) ell => u.val.val) (fun _ _ h => Subtype.ext (Units.ext h))
  have h := Nat.card_le_card_of_injective
    (fun u : BoxClass (ZMod 3) G ell => (u.toMul.1.val, u.toMul.2))
    (by
      intro x y hxy
      exact Additive.toMul.injective
        (Prod.ext (Units.ext (congrArg Prod.fst hxy))
          (congrArg (fun z : Residue (ZMod 3) G × Top (ZMod 3) ell => z.2) hxy)))
  simpa only [Nat.card_eq_fintype_card (α := BoxClass (ZMod 3) G ell),
    Nat.card_prod, Nat.card_congr e, Nat.card_eq_fintype_card (α := Fin G.natDegree → ZMod 3),
    Fintype.card_fun, Fintype.card_fin, top_card, ZMod.card, pow_add] using h

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_box_card_le
