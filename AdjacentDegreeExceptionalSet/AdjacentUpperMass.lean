/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.PrincipalFourierTerm

@[expose] public section

open scoped BigOperators
open Polynomial UniqueFactorizationMonoid
open AdjacentDegreeExceptionalSet AdjacentDegreeExceptionalSet.ArithmeticEuler
open AdjacentDegreeExceptionalSet.Ternary AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section
open Classical

set_option maxHeartbeats 1200000

private def sqfreeDenoms (B : ℕ) : Finset TernaryPoly :=
  ((Finset.range (B + 1)).biUnion (monics (ZMod 3))).filter Squarefree

private theorem mem_sqfreeDenoms_iff {B : ℕ} {G : TernaryPoly} :
    G ∈ sqfreeDenoms B ↔ G.Monic ∧ G.natDegree ≤ B ∧ Squarefree G := by
  unfold sqfreeDenoms
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨d, hd, hGd⟩, hsq⟩
    obtain ⟨hm, heq⟩ := mem_monics_iff.mp hGd
    exact ⟨hm, by rw [heq]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd), hsq⟩
  · rintro ⟨hm, hdeg, hsq⟩
    exact ⟨⟨G.natDegree, Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg),
      mem_monics_iff.mpr ⟨hm, rfl⟩⟩, hsq⟩

private theorem numerator_card {G : TernaryPoly} (hG : G.Monic) :
    (adjacentNumerators G).card = adjacentTotient G := by
  letI : Fintype (Residue (ZMod 3) G) := HayesCharacterEstimates.residueFintype G hG.ne_zero
  letI : Fintype (Residue (ZMod 3) G)ˣ := Fintype.ofFinite _
  have h := sum_adjacentNumerators_eq_sum_units hG (fun _ => 1) (fun _ => 1)
    (fun _ _ _ _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
  rw [adjacentTotient, Nat.card_eq_fintype_card]
  exact_mod_cast h

theorem adjacent_step3_upper_mass {n : ℕ} (s : AdjacentPrincipalSpectrum n) :
    ∑ χ, ‖s.upper χ‖ ^ 2 ≤
      5 * ((adjacentCutoff n : ℝ) + 1) * ((3 : ℝ) ^ n) ^ 2 := by
  let B := adjacentCutoff n
  letI : Fintype (AdjacentReducedFraction B) := Fintype.ofInjective s.center s.center.injective
  let W : ℝ := ((3 : ℝ)^n)^2
  have hrestrict :
      (∑ χ, ‖s.upper χ‖ ^ 2) = ∑ AG : AdjacentReducedFraction B, ‖s.upper (s.center AG)‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image s.center))]
    · rw [Finset.sum_image (fun a _ b _ h => s.center.injective h)]
    · intro χ _ hnot
      rw [s.upper_off_centers χ (by
        rintro ⟨AG, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨AG, Finset.mem_univ _, rfl⟩))]
      simp
  have hsub : (∑ AG : AdjacentReducedFraction B, ‖s.upper (s.center AG)‖ ^ 2) =
      ∑ AG ∈ (Finset.univ : Finset (AdjacentReducedFraction B)).filter (fun AG => Squarefree AG.val.2),
        W / (adjacentTotient AG.val.2 : ℝ)^2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro AG _
    exact s.upper_center_norm_sq AG
  have hreindex :
      (∑ AG ∈ (Finset.univ : Finset (AdjacentReducedFraction B)).filter (fun AG => Squarefree AG.val.2),
        W / (adjacentTotient AG.val.2 : ℝ)^2) =
      ∑ G ∈ sqfreeDenoms B, ∑ _A ∈ adjacentNumerators G, W / (adjacentTotient G : ℝ)^2 := by
    let term (GA : Σ _ : TernaryPoly, TernaryPoly) : ℝ := W / (adjacentTotient GA.1 : ℝ)^2
    have hSigma := Finset.sum_sigma (s := sqfreeDenoms B) (t := adjacentNumerators) (f := term)
    rw [← hSigma]
    refine Finset.sum_bij (fun AG _ => (⟨AG.val.2, AG.val.1⟩ : Σ _ : TernaryPoly, TernaryPoly)) ?_ ?_ ?_ ?_
    · intro AG hAG
      have hsq : Squarefree AG.val.2 := (Finset.mem_filter.mp hAG).2
      exact Finset.mem_sigma.mpr
        ⟨mem_sqfreeDenoms_iff.mpr ⟨AG.property.1, AG.property.2.1, hsq⟩, AG.property.2.2⟩
    · intro AG₁ _ AG₂ _ heq
      apply Subtype.ext
      apply Prod.ext
      · exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      · exact (Sigma.mk.inj_iff.mp heq).1
    · rintro ⟨G, A⟩ hGA
      obtain ⟨hGmem, hAmem⟩ := Finset.mem_sigma.mp hGA
      obtain ⟨hGm, hGdeg, hGsq⟩ := mem_sqfreeDenoms_iff.mp hGmem
      exact ⟨⟨(A, G), hGm, hGdeg, hAmem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGsq⟩, rfl⟩
    · intros
      rfl
  rw [hrestrict, hsub, hreindex]
  have hsum : (∑ G ∈ sqfreeDenoms B, ∑ _A ∈ adjacentNumerators G, W / (adjacentTotient G : ℝ)^2) =
      W * ∑ G ∈ sqfreeDenoms B, (adjacentTotient G : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G hG
    simp only [Finset.sum_const, nsmul_eq_mul, numerator_card (mem_sqfreeDenoms_iff.mp hG).1]
    by_cases h : (adjacentTotient G : ℝ) = 0
    · simp [h]
    · field_simp [h]
      <;> ring
  rw [hsum]
  have hdenom : (∑ G ∈ sqfreeDenoms B, (adjacentTotient G : ℝ)⁻¹) ≤ 3 * (B + 1 : ℝ) := by
    have hset : sqfreeDenoms B = (Finset.range (B + 1)).biUnion
        (fun d => (monics (ZMod 3) d).filter Squarefree) := by
      ext G
      rw [mem_sqfreeDenoms_iff, Finset.mem_biUnion]
      constructor
      · rintro ⟨hm, hd, hs⟩
        exact ⟨G.natDegree, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨mem_monics_iff.mpr ⟨hm, rfl⟩, hs⟩⟩
      · rintro ⟨d, hd, hG⟩
        obtain ⟨hm, he⟩ := mem_monics_iff.mp (Finset.mem_filter.mp hG).1
        exact ⟨hm, by have := Finset.mem_range.mp hd; omega, (Finset.mem_filter.mp hG).2⟩
    have hdis : ∀ i j : ℕ, i ≠ j →
        Disjoint ((monics (ZMod 3) i).filter Squarefree) ((monics (ZMod 3) j).filter Squarefree) := by
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro G hi hj
      exact hij (((mem_monics_iff.mp (Finset.mem_filter.mp hi).1).2).symm.trans
        (mem_monics_iff.mp (Finset.mem_filter.mp hj).1).2)
    rw [hset, Finset.sum_biUnion (fun {_} _ {_} _ hij => hdis _ _ hij)]
    calc
      _ ≤ ∑ _d ∈ Finset.range (B + 1), (3 : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        exact (sqfree_totient_sum_lt_three d).le
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  calc
    _ ≤ W * (3 * (B + 1 : ℝ)) := mul_le_mul_of_nonneg_left hdenom (by positivity)
    _ ≤ _ := by
      change W * (3 * (B + 1 : ℝ)) ≤ 5 * (B + 1 : ℝ) * W
      have h : (0 : ℝ) ≤ (B + 1 : ℝ) * W := by positivity
      nlinarith

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_step3_upper_mass
