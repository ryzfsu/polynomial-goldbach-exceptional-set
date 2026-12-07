/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-!
# Main theorem

For each natural number n ≥ 2, let E(n) be the number of monic
polynomials F of degree n over F₃ for which no ordered pair of monic
irreducible polynomials of degrees n − 1 and n, respectively, sums to F.
Then E(n) ≤ min(3^n, 3^90 n³ √(3^n)).
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace AdjacentDegreeExceptionalSet

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev Poly := Polynomial K
abbrev Residue (M : Poly K) := Poly K ⧸ Ideal.span {M}
abbrev DirichletChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ) ℂ
abbrev HayesChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ × K) ℂ

def monics (n : ℕ) : Finset (Poly K) := by
  classical
  exact Finset.univ.image (fun a : Fin n → K => X ^ n + ∑ i : Fin n, monomial i (a i))

def primes (j : ℕ) : Finset (Poly K) := by
  classical
  exact (monics K j).filter Irreducible

def reprCount (n : ℕ) (F : Poly K) : ℕ := by
  classical
  exact ((primes K (n - 1)).filter (fun P => Irreducible (F - P))).card

end

namespace Exceptional

noncomputable section

open Classical in
def ExceptionalSetBound : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (((monics (ZMod 3) n).filter fun F => reprCount (ZMod 3) n F = 0).card : ℝ) ≤
      min (3 ^ n) ((3 : ℝ)^90 * (n : ℝ)^3 * Real.sqrt ((3 : ℝ)^n))

end
end Exceptional

open Exceptional

noncomputable section

/--
For each natural number n ≥ 2, let E(n) be the number of monic
polynomials F of degree n over F₃ for which no ordered pair of monic
irreducible polynomials of degrees n − 1 and n, respectively, sums to F.
Then E(n) ≤ min(3^n, 3^90 n³ √(3^n)).
-/
theorem exceptional_set_sqrt_bound : ExceptionalSetBound := by
  sorry

end
end AdjacentDegreeExceptionalSet
