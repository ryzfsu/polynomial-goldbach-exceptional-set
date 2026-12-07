/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.Core.PrincipalEuler
public import AdjacentDegreeExceptionalSet.SingularTail

@[expose] public section

open scoped BigOperators
open Filter Polynomial AdjacentDegreeExceptionalSet AdjacentDegreeExceptionalSet.ArithmeticEuler

namespace AdjacentDegreeExceptionalSet.EulerProduct

noncomputable section
open Classical

abbrev TernaryPoly := AdjacentDegreeExceptionalSet.Poly (ZMod 3)

def primeLoss (d : ℕ) : ℝ := ((3 : ℝ)^d - 1)⁻¹ ^ 2

def primeIncrement (F P : TernaryPoly) : ℝ :=
  if P ∣ F then ((3 : ℝ)^P.natDegree - 1)⁻¹ else -primeLoss P.natDegree

def primeLayerProduct (F : TernaryPoly) (d : ℕ) : ℝ :=
  ∏ P ∈ primes (ZMod 3) d, (1 + primeIncrement F P)

def degreeEulerProduct (F : TernaryPoly) (B : ℕ) : ℝ :=
  primeLayerProduct F 1 * ∏ j ∈ Finset.range B, primeLayerProduct F (j + 2)

private theorem primes_card_bound (d : ℕ) :
    (primes (ZMod 3) d).card ≤ 3 ^ d := by
  have h := Finset.card_filter_le (s := monics (ZMod 3) d) Irreducible
  simpa [primes, monics_card, ZMod.card] using h

private theorem denominator_pos {d : ℕ} (hd : 1 ≤ d) : 0 < (3 : ℝ)^d - 1 := by
  have h : (3 : ℝ)^1 ≤ (3 : ℝ)^d := pow_le_pow_right₀ (by norm_num) hd
  norm_num at h
  linarith

private theorem localFactor_ge (F P : TernaryPoly) {d : ℕ}
    (hP : P ∈ primes (ZMod 3) d) (hd : 1 ≤ d) :
    1 - primeLoss d ≤ 1 + primeIncrement F P := by
  have he := (ArithmeticEuler.mem_primes_iff.mp hP).2.1
  rw [primeIncrement, he]
  split_ifs
  · have h := (inv_pos.mpr (denominator_pos hd)).le
    have h' : 0 ≤ primeLoss d := by unfold primeLoss; positivity
    linarith
  · exact le_rfl

private theorem layerLoss_le (j : ℕ) :
    (3 : ℝ)^(j + 2) * primeLoss (j + 2) ≤ (9 / 64 : ℝ) * (1 / 3 : ℝ)^j := by
  let x : ℝ := (3 : ℝ)^(j + 2)
  have hx : (9 : ℝ) ≤ x := by
    change (9 : ℝ) ≤ (3 : ℝ)^(j + 2)
    rw [pow_add]
    have h : (3 : ℝ)^0 ≤ (3 : ℝ)^j := pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)
    norm_num at h ⊢
    linarith
  have hp : 0 < x - 1 := by linarith
  have hq : 0 < x := by linarith
  have hinv : (x - 1)⁻¹ ≤ (9 / 8 : ℝ) / x := by
    rw [inv_eq_one_div, div_le_div_iff₀ hp hq]
    linarith
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hinv 2
  calc
    x * primeLoss (j + 2) ≤ x * ((9 / 8 : ℝ) / x)^2 :=
      mul_le_mul_of_nonneg_left hsq hq.le
    _ = (81 / 64 : ℝ) / x := by field_simp <;> ring
    _ = (9 / 64 : ℝ) * (1 / 3 : ℝ)^j := by
      dsimp [x]
      rw [pow_add, div_pow]
      norm_num
      field_simp
      <;> ring

private theorem linear_lower (F : TernaryPoly) :
    (27 / 64 : ℝ) ≤ primeLayerProduct F 1 := by
  calc
    (27 / 64 : ℝ) = (3 / 4 : ℝ)^3 := by norm_num
    _ ≤ (3 / 4 : ℝ)^((primes (ZMod 3) 1).card) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simpa using primes_card_bound 1)
    _ = ∏ _P ∈ primes (ZMod 3) 1, (3 / 4 : ℝ) := by rw [Finset.prod_const]
    _ ≤ primeLayerProduct F 1 := by
      apply Finset.prod_le_prod₀ (by intros; norm_num)
      intro P hP
      have h := localFactor_ge F P hP (by decide : 1 ≤ 1)
      have hLoss : primeLoss 1 = (1 / 4 : ℝ) := by norm_num [primeLoss]
      rw [hLoss] at h
      linarith only [h]

private theorem layer_lower (F : TernaryPoly) (j : ℕ) :
    1 - (9 / 64 : ℝ) * (1 / 3 : ℝ)^j ≤ primeLayerProduct F (j + 2) := by
  let d := j + 2
  have hv : 0 ≤ primeLoss d := by unfold primeLoss; positivity
  have hsum : (∑ _P ∈ primes (ZMod 3) d, primeLoss d) ≤
      (9 / 64 : ℝ) * (1 / 3 : ℝ)^j := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (3 : ℝ)^d * primeLoss d := by
        apply mul_le_mul_of_nonneg_right _ hv
        exact_mod_cast primes_card_bound d
      _ ≤ _ := layerLoss_le j
  have hp : (1 / 3 : ℝ)^j ≤ 1 := by
    simpa using pow_le_pow_of_le_one (a := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) (Nat.zero_le j)
  have hsingle : ∀ P ∈ primes (ZMod 3) d, primeLoss d ≤ 1 := by
    intro P hP
    have h := Finset.single_le_sum (f := fun _ : TernaryPoly => primeLoss d)
      (fun _ _ => hv) hP
    linarith
  calc
    _ ≤ 1 - ∑ _P ∈ primes (ZMod 3) d, primeLoss d := by linarith
    _ ≤ ∏ _P ∈ primes (ZMod 3) d, (1 - primeLoss d) :=
      prod_one_sub_ge_one_sub_sum _ _ (fun _ _ => hv) hsingle
    _ ≤ _ :=
      Finset.prod_le_prod₀ (fun P hP => sub_nonneg.mpr (hsingle P hP))
        (fun P hP => localFactor_ge F P hP (by dsimp [d]; omega))

private theorem geometric_budget (B : ℕ) :
    (∑ j ∈ Finset.range B, (9 / 64 : ℝ) * (1 / 3 : ℝ)^j) =
      (27 / 128 : ℝ) * (1 - (1 / 3 : ℝ)^B) := by
  induction B with
  | zero => simp
  | succ B ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem degreeEulerProduct_lower (F : TernaryPoly) (B : ℕ) :
    (135 / 512 : ℝ) ≤ degreeEulerProduct F B := by
  let v (j : ℕ) : ℝ := (9 / 64 : ℝ) * (1 / 3 : ℝ)^j
  have h0 (j : ℕ) : 0 ≤ v j := by dsimp [v]; positivity
  have h1 (j : ℕ) : v j ≤ 1 := by
    have h : (1 / 3 : ℝ)^j ≤ 1 := by
      simpa using pow_le_pow_of_le_one (a := (1 / 3 : ℝ))
        (by norm_num) (by norm_num) (Nat.zero_le j)
    dsimp [v]
    linarith
  have hsum : ∑ j ∈ Finset.range B, v j ≤ (3 / 8 : ℝ) := by
    change (∑ j ∈ Finset.range B, (9 / 64 : ℝ) * (1 / 3 : ℝ)^j) ≤ _
    rw [geometric_budget]
    linarith [show 0 ≤ (1 / 3 : ℝ)^B by positivity]
  have htail : (5 / 8 : ℝ) ≤ ∏ j ∈ Finset.range B, primeLayerProduct F (j + 2) := by
    calc
      _ ≤ 1 - ∑ j ∈ Finset.range B, v j := by linarith
      _ ≤ ∏ j ∈ Finset.range B, (1 - v j) :=
        prod_one_sub_ge_one_sub_sum _ v (fun j _ => h0 j) (fun j _ => h1 j)
      _ ≤ _ := Finset.prod_le_prod₀ (fun j _ => sub_nonneg.mpr (h1 j))
        (fun j _ => layer_lower F j)
  calc
    _ = (27 / 64 : ℝ) * (5 / 8 : ℝ) := by norm_num
    _ ≤ _ := mul_le_mul (linear_lower F) htail (by norm_num) (by linarith [linear_lower F])

#print axioms degreeEulerProduct_lower

end
end AdjacentDegreeExceptionalSet.EulerProduct
