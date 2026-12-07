/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.ExceptionalBound
public import AdjacentDegreeExceptionalSet.FiniteTransfer

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

theorem adjacent_variance_arithmetic (n : ℕ) (hn : 180 ≤ n) :
    let B := (n - 1) / 2
    let p : ℝ := 3 ^ n
    let q : ℝ := 3 ^ (n - 1)
    let s : ℝ := 3 ^ B
    2 * (((n : ℝ) ^ 2 * p ^ 2 / s) * ((n - 1 : ℕ) * p * q) +
      (((n - 1 : ℕ) : ℝ) ^ 2 * q ^ 2 / s) *
        (5 * ((B : ℝ) + 1) * p ^ 2)) ≤
      p * (4 * (n : ℝ) ^ 3 * p ^ 2 * Real.sqrt p) := by
  let B := (n - 1) / 2
  let p : ℝ := 3 ^ n
  let q : ℝ := 3 ^ (n - 1)
  let s : ℝ := 3 ^ B
  change 2 * (((n : ℝ) ^ 2 * p ^ 2 / s) * ((n - 1 : ℕ) * p * q) +
      (((n - 1 : ℕ) : ℝ) ^ 2 * q ^ 2 / s) *
        (5 * ((B : ℝ) + 1) * p ^ 2)) ≤
      p * (4 * (n : ℝ) ^ 3 * p ^ 2 * Real.sqrt p)
  have hq : q = p / 3 := by
    have he : n = n - 1 + 1 := by omega
    have hpq : p = q * 3 := by
      dsimp [p, q]
      conv_lhs => rw [he, pow_succ]
    linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hprev : (((n - 1 : ℕ) : ℝ)) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hsq : (((n - 1 : ℕ) : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hprev 2
  have hBn : 5 * (B + 1) ≤ 3 * n := by dsimp [B]; omega
  have hB : 5 * ((B : ℝ) + 1) ≤ 3 * (n : ℝ) := by exact_mod_cast hBn
  have hdegree : n ≤ 2 * B + 2 := by dsimp [B]; omega
  have hpSquare : p ≤ (3 * s) ^ 2 := by
    calc
      p ≤ (3 : ℝ) ^ (2 * B + 2) := pow_le_pow_right₀ (by norm_num) hdegree
      _ = (3 * s) ^ 2 := by rw [pow_add, Nat.mul_comm 2 B, pow_mul]; dsimp [s]; ring
  have hroot : Real.sqrt p ≤ 3 * s := by
    simpa only [Real.sqrt_sq (show 0 ≤ 3 * s by positivity)]
      using Real.sqrt_le_sqrt hpSquare
  have hratio : p / s ≤ 3 * Real.sqrt p := by
    apply (div_le_iff₀ hs).2
    calc
      p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp.le).symm
      _ ≤ Real.sqrt p * (3 * s) :=
        mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg p)
      _ = (3 * Real.sqrt p) * s := by ring
  rw [hq]
  calc
    _ ≤ 2 * (((n : ℝ) ^ 2 * p ^ 2 / s) * ((n : ℝ) * p * (p / 3)) +
      ((n : ℝ) ^ 2 * (p / 3) ^ 2 / s) * (3 * (n : ℝ) * p ^ 2)) := by gcongr
    _ = (4 / 3 : ℝ) * (n : ℝ) ^ 3 * p ^ 3 * (p / s) := by ring
    _ ≤ (4 / 3 : ℝ) * (n : ℝ) ^ 3 * p ^ 3 * (3 * Real.sqrt p) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

theorem ternary_zero_count_of_bessel_2304 {ι : Type*} [DecidableEq ι]
    (targets : Finset ι) (count main : ι → ℝ) (n : ℕ)
    (_hn : 180 ≤ n) (hcard : (targets.card : ℝ) ≤ 3 ^ n)
    (hmain : ∀ i ∈ targets, (3 : ℝ)^n / 24 ≤ main i)
    (hbudget : (∑ i ∈ targets, (count i - main i)^2) ≤
      4 * (n : ℝ)^3 * ((3 : ℝ)^n)^2 * Real.sqrt ((3 : ℝ)^n)) :
    ((targets.filter fun i => count i = 0).card : ℝ) ≤
      min (3 ^ n) (2304 * (n : ℝ)^3 * Real.sqrt ((3 : ℝ)^n)) := by
  have hfilter : ((targets.filter fun i => count i = 0).card : ℝ) ≤ 3 ^ n :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hcard
  apply le_min hfilter
  have h := zero_count_mul_sq_le targets count main ((3 : ℝ)^n / 24)
    (4 * (n : ℝ)^3 * ((3 : ℝ)^n)^2 * Real.sqrt ((3 : ℝ)^n))
    (by positivity) hmain hbudget
  have h' : ((targets.filter fun i => count i = 0).card : ℝ) *
      ((3 : ℝ)^n)^2 ≤
      (2304 * (n : ℝ)^3 * Real.sqrt ((3 : ℝ)^n)) * ((3 : ℝ)^n)^2 := by
    nlinarith only [h]
  exact (mul_le_mul_iff_right₀ (show 0 < ((3 : ℝ)^n)^2 by positivity)).mp
    (by simpa only [mul_comm (((3 : ℝ)^n)^2)] using h')

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_variance_arithmetic
#print axioms AdjacentDegreeExceptionalSet.Exceptional.ternary_zero_count_of_bessel_2304
