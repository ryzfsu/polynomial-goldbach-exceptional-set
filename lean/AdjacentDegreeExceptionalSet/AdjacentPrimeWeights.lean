/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.PrimeExceptional
public import AdjacentDegreeExceptionalSet.FiniteConvolution
public import AdjacentDegreeExceptionalSet.BallBoxPhase

@[expose] public section

open Polynomial

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section
open Classical

abbrev AdjacentVectors (n : ℕ) := Fin n → ZMod 3

def adjacentPolynomial {n : ℕ} (x : AdjacentVectors n) : TernaryPoly :=
  Polynomial.ofFn n x

def adjacentTarget (n : ℕ) (F : TernaryPoly) : AdjacentVectors n :=
  fun i => (F - X ^ n - X ^ (n - 1)).coeff i.val

def adjacentLowerWeight (n : ℕ) (x : AdjacentVectors n) : ℝ :=
  if (adjacentPolynomial x).coeff (n - 1) = 0 then
    (irrWeight (ZMod 3) (n - 1) (X ^ (n - 1) + adjacentPolynomial x) : ℝ)
  else 0

def adjacentUpperWeight (n : ℕ) (x : AdjacentVectors n) : ℝ :=
  (irrWeight (ZMod 3) n (X ^ n + adjacentPolynomial x) : ℝ)

end
end AdjacentDegreeExceptionalSet.Exceptional
