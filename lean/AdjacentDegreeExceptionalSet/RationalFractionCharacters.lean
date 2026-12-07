/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentSpectrumDef

@[expose] public section

open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section
open Classical

def omega3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private theorem omega3_cube : omega3 ^ 3 = 1 := by
  let t : ℝ := Real.sqrt 3 / 2
  have ht : t ^ 2 = 3 / 4 := by
    dsimp [t]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  apply Complex.ext
  · simp only [omega3, pow_three, Complex.mul_re, Complex.mul_im, Complex.one_re]
    calc
      _ = -1 / 8 + (3 / 2 : ℝ) * t ^ 2 := by dsimp [t]; ring
      _ = 1 := by rw [ht]; norm_num
  · simp only [omega3, pow_three, Complex.mul_re, Complex.mul_im, Complex.one_im]
    calc
      _ = t * (3 / 4 - t ^ 2) := by dsimp [t]; ring
      _ = 0 := by rw [ht]; ring

private theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [omega3, Complex.one_re] at hr
  norm_num at hr

private theorem omega3_sq_ne_one : omega3 ^ 2 ≠ 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  intro h
  have hr := congrArg Complex.re h
  simp only [omega3, pow_two, Complex.mul_re, Complex.one_re] at hr
  nlinarith

private theorem omega3_sq_ne_omega3 : omega3 ^ 2 ≠ omega3 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro h
  have hi := congrArg Complex.im h
  simp only [omega3, pow_two, Complex.mul_im] at hi
  nlinarith

def adjacentPsi : AddChar (ZMod 3) ℂ where
  toFun x := omega3 ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hval : (a + b).val = (a.val + b.val) % 3 := ZMod.val_add a b
    have hdiv : 3 * ((a.val + b.val) / 3) + (a.val + b.val) % 3 = a.val + b.val :=
      Nat.div_add_mod (a.val + b.val) 3
    calc
      _ = omega3 ^ ((a.val + b.val) % 3) := by rw [hval]
      _ = omega3 ^ (3 * ((a.val + b.val) / 3)) * omega3 ^ ((a.val + b.val) % 3) := by
        rw [pow_mul, omega3_cube, one_pow, one_mul]
      _ = _ := by rw [← pow_add, hdiv, pow_add]

theorem adjacentPsi_ne_one : adjacentPsi ≠ 1 := by
  intro h
  have h1 := congrArg (fun c : AddChar (ZMod 3) ℂ => c 1) h
  change omega3 ^ (1 : ZMod 3).val = 1 at h1
  simp only [ZMod.val_one, pow_one] at h1
  exact omega3_ne_one h1

theorem adjacentPsi_injective : Function.Injective adjacentPsi := by
  intro a b h
  change omega3 ^ a.val = omega3 ^ b.val at h
  have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by have := a.val_lt; omega
  have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by have := b.val_lt; omega
  apply ZMod.val_injective
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rw [ha, hb] at h ⊢ <;> simp only [pow_zero, pow_one] at h <;> try rfl
  all_goals
    exfalso
    first
    | exact omega3_ne_one h
    | exact omega3_ne_one h.symm
    | exact omega3_sq_ne_one h
    | exact omega3_sq_ne_one h.symm
    | exact omega3_sq_ne_omega3 h
    | exact omega3_sq_ne_omega3 h.symm

def adjacentCharacterFun (n : ℕ) (s : AdjacentVectors n) : AddChar (AdjacentVectors n) ℂ where
  toFun x := adjacentPsi (∑ j, s j * x j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private theorem adjacentCharacterFun_injective (n : ℕ) : Function.Injective (adjacentCharacterFun n) := by
  intro s t h
  funext i
  have he := congrArg (fun c : AddChar (AdjacentVectors n) ℂ =>
    c (fun j => if j = i then (1 : ZMod 3) else 0)) h
  have hsum (v : AdjacentVectors n) :
      (∑ j : Fin n, v j * (if j = i then (1 : ZMod 3) else 0)) = v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change adjacentPsi (∑ j, s j * (if j = i then (1 : ZMod 3) else 0)) =
    adjacentPsi (∑ j, t j * (if j = i then (1 : ZMod 3) else 0)) at he
  rw [hsum s, hsum t] at he
  exact adjacentPsi_injective he

def adjacentCharacter (n : ℕ) : AdjacentVectors n ≃ AddChar (AdjacentVectors n) ℂ :=
  Equiv.ofBijective (adjacentCharacterFun n) (by
    have hinj := adjacentCharacterFun_injective n
    have hle : Fintype.card (AddChar (AdjacentVectors n) ℂ) ≤ Fintype.card (AdjacentVectors n) :=
      AddChar.card_addChar_le (AdjacentVectors n) ℂ
    refine ⟨hinj, ?_⟩
    by_contra hnot
    exact (not_lt_of_ge hle) (Fintype.card_lt_of_injective_not_surjective _ hinj hnot))

theorem adjacentCharacter_apply (n : ℕ) (s x : AdjacentVectors n) :
    adjacentCharacter n s x = adjacentPsi (∑ j, s j * x j) := rfl

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacentPsi_ne_one
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacentPsi_injective
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacentCharacter_apply
