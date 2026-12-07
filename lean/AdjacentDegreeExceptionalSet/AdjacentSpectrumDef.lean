/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentPrimeWeights
public import AdjacentDegreeExceptionalSet.AdjacentUniformBallError
public import AdjacentDegreeExceptionalSet.EulerCutoff

@[expose] public section

open scoped BigOperators
open Polynomial

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section
open Classical

def adjacentInverseMain (n : ℕ) (upper lower : AddChar (AdjacentVectors n) ℂ → ℂ)
    (x : AdjacentVectors n) : ℝ :=
  ((∑ χ, upper χ * lower χ * χ (-x)) / (3 : ℂ)^n).re

def adjacentCutoff (n : ℕ) : ℕ := (n - 1) / 2

def adjacentNumerators (G : TernaryPoly) : Finset TernaryPoly :=
  ((Finset.univ : Finset (AdjacentVectors G.natDegree)).image adjacentPolynomial).filter
    (fun A => IsCoprime A G)

abbrev AdjacentReducedFraction (B : ℕ) :=
  {AG : TernaryPoly × TernaryPoly //
    AG.2.Monic ∧ AG.2.natDegree ≤ B ∧ AG.1 ∈ adjacentNumerators AG.2}

def adjacentResPair (A G g : TernaryPoly) : ZMod 3 :=
  ((A * g) %ₘ G).coeff (G.natDegree - 1)

def adjacentFractionPhase (psi : AddChar (ZMod 3) ℂ) (A G F : TernaryPoly) : ℂ :=
  psi (-(adjacentResPair A G F))

def adjacentTotient (G : TernaryPoly) : ℕ :=
  Nat.card (Residue (ZMod 3) G)ˣ

/-- The residue average and the exact phase from translating out the monic term. -/
def adjacentShiftedPrincipal (psi : AddChar (ZMod 3) ℂ) (m : ℕ) (A G : TernaryPoly) : ℂ :=
  (3 : ℂ)^m *
    ((∑ H ∈ adjacentNumerators G, psi (adjacentResPair A G H)) / (adjacentTotient G : ℂ)) *
    psi (-(adjacentResPair A G (X ^ m)))

/-- Agreement in all digits paired with coefficients below degree `n - 1`. -/
def adjacentSameLowDigits {n : ℕ} (a b : AdjacentVectors n) : Prop :=
  ∀ i : Fin n, i.val < n - 1 → a i = b i

def adjacentTruncatedSeries (B : ℕ) (F : TernaryPoly) : ℝ :=
  ∑ T ∈ (AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B).powerset.filter
      (fun T => (∑ P ∈ T, P.natDegree) ≤ B),
    ∏ P ∈ T, AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F P

/-- Principal factors on the finite dual and their common support. -/
structure AdjacentPrincipalSpectrum (n : ℕ) where
  psi : AddChar (ZMod 3) ℂ
  psi_nontrivial : psi ≠ 1
  character : AdjacentVectors n ≃ AddChar (AdjacentVectors n) ℂ
  character_apply : ∀ s x, character s x = psi (∑ j, s j * x j)
  upper : AddChar (AdjacentVectors n) ℂ → ℂ
  lower : AddChar (AdjacentVectors n) ℂ → ℂ
  center : AdjacentReducedFraction (adjacentCutoff n) ↪ AddChar (AdjacentVectors n) ℂ
  center_jet : ∀ AG,
    let s := character.symm (center AG)
    let S := X * adjacentPolynomial s
    let d := AG.val.2.natDegree
    X ^ (n + 1) ∣ AG.val.2.reflect d * S - AG.val.1.reflect d
  box_coefficient : ∀ (χ : AddChar (AdjacentVectors n) ℂ) (m : ℕ), (m = n ∨ m = n - 1) →
    let S := X * adjacentPolynomial (character.symm χ)
    ∃ U V C D : TernaryPoly,
      BallCenter (adjacentCutoff n) S U V ∧
      let d := max U.natDegree V.natDegree
      let k := adjacentCutoff n + d + 1
      let ell := m - (adjacentCutoff n + d)
      X ^ (m + 2) ∣ V * C - U ∧
      S = C + X ^ k * D ∧
      ∃ hG : (V.reflect d).Monic,
        letI := adjacentBoxFintype hG ell
        (if m = n then upper χ else lower χ) =
          psi (-(S.coeff (m + 1))) *
            (phaseCoefficient (ballBoxPhase hG (U.reflect d) D ell psi) 1 * (3 : ℂ)^m)
  upper_off_centers : ∀ χ, (¬ ∃ AG, center AG = χ) → upper χ = 0
  upper_at_center : ∀ AG,
    upper (center AG) = adjacentShiftedPrincipal psi n AG.val.1 AG.val.2
  lower_centers_distinct : ∀ AG AH,
    adjacentSameLowDigits (character.symm (center AG)) (character.symm (center AH)) → AG = AH
  lower_fiber_card : ∀ AG,
    ((Finset.univ : Finset (AdjacentVectors n)).filter
      (fun x => adjacentSameLowDigits x (character.symm (center AG)))).card = 3
  lower_on_fiber : ∀ AG x,
    adjacentSameLowDigits x (character.symm (center AG)) →
      lower (character x) = adjacentShiftedPrincipal psi (n - 1) AG.val.1 AG.val.2
  lower_off_fibers : ∀ x,
    (¬ ∃ AG, adjacentSameLowDigits x (character.symm (center AG))) → lower (character x) = 0
  upper_center_norm_sq : ∀ AG, let G := AG.val.2
    ‖upper (center AG)‖ ^ 2 =
      if Squarefree G then ((3 : ℝ)^n)^2 / (adjacentTotient G : ℝ)^2 else 0
  center_product : ∀ AG F, F ∈ monics (ZMod 3) n →
    let A := AG.val.1
    let G := AG.val.2
    let χ := center AG
    upper χ * lower χ * χ (-adjacentTarget n F) =
      if Squarefree G then
        (3 : ℂ)^n * (3 : ℂ)^(n - 1) /
          (adjacentTotient G : ℂ)^2 * adjacentFractionPhase psi A G F
      else 0

end
end AdjacentDegreeExceptionalSet.Exceptional
