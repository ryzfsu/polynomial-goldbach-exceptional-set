/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentSpectrumDef
public import AdjacentDegreeExceptionalSet.AdjacentPrincipalPhase
public import AdjacentDegreeExceptionalSet.AdjacentReflectCoprime
public import AdjacentDegreeExceptionalSet.AdjacentRamanujanCRT
public import AdjacentDegreeExceptionalSet.RationalFractionCharacters

/-!
# Principal support of the spectrum

The character construction in `RationalFractionCharacters` yields a principal
spectrum for each degree covered by the main estimate.
-/

@[expose] public section

open scoped BigOperators
open Polynomial UniqueFactorizationMonoid
open AdjacentDegreeExceptionalSet AdjacentDegreeExceptionalSet.ArithmeticEuler
open AdjacentDegreeExceptionalSet.Ternary AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section
open Classical

set_option maxHeartbeats 1500000

/-! ### 2. Top-jet orthogonality on `Top (ZMod 3) ell` -/

private def topPoly (ell : ℕ) (digits : Fin ell → ZMod 3) : TernaryPoly :=
  1 + ∑ i : Fin ell, monomial (i.val + 1) (digits i)

private theorem topPoly_coeff_zero (ell : ℕ) (digits : Fin ell → ZMod 3) :
    (topPoly ell digits).coeff 0 = 1 := by
  unfold topPoly
  rw [coeff_add, coeff_one_zero, finsetSum_coeff]
  have hz : (∑ i : Fin ell, (monomial (i.val + 1) (digits i)).coeff 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_monomial, ite_eq_right (Nat.succ_ne_zero i.val)]
  rw [hz, add_zero]

private theorem topPoly_coeff_succ (ell : ℕ) (digits : Fin ell → ZMod 3) (i : Fin ell) :
    (topPoly ell digits).coeff (i.val + 1) = digits i := by
  unfold topPoly
  rw [coeff_add, coeff_one, ite_eq_right (Nat.succ_ne_zero i.val), zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [coeff_monomial]
  · intro j _ hji
    rw [coeff_monomial, ite_eq_right]
    intro h
    exact hji (Fin.ext (by omega))
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem topPoly_isUnit (ell : ℕ) (digits : Fin ell → ZMod 3) :
    IsUnit (truncMk (ZMod 3) ell (topPoly ell digits)) := by
  have hdvd : (X : TernaryPoly) ∣ topPoly ell digits - 1 := by
    apply Polynomial.X_dvd_iff.mpr
    simp [coeff_sub, topPoly_coeff_zero]
  obtain ⟨g, hg⟩ := hdvd
  have hnil : IsNilpotent (truncMk (ZMod 3) ell (topPoly ell digits) - 1) := by
    refine ⟨ell + 1, ?_⟩
    rw [← map_one (truncMk (ZMod 3) ell), ← map_sub, hg, ← map_pow, mul_pow]
    have hX0 : truncMk (ZMod 3) ell ((X : TernaryPoly) ^ (ell + 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_mul, hX0, zero_mul]
  simpa using hnil.isUnit_add_right_of_commute (isUnit_one : IsUnit (1 : Truncated (ZMod 3) ell))
    (Commute.all _ _)

private def topOfDigits (ell : ℕ) (digits : Fin ell → ZMod 3) : Top (ZMod 3) ell :=
  ⟨(topPoly_isUnit ell digits).unit, Units.ext (by
    change constant (ZMod 3) ell ((topPoly_isUnit ell digits).unit : Truncated (ZMod 3) ell) = 1
    rw [IsUnit.unit_spec, constant_mk, topPoly_coeff_zero])⟩

private theorem topOfDigits_injective (ell : ℕ) : Function.Injective (topOfDigits ell) := by
  intro d₁ d₂ h
  have hmk : truncMk (ZMod 3) ell (topPoly ell d₁) = truncMk (ZMod 3) ell (topPoly ell d₂) := by
    have hv := congrArg (fun u : Top (ZMod 3) ell => u.val.val) h
    simpa only [topOfDigits, IsUnit.unit_spec] using hv
  have hdvd : (X : TernaryPoly) ^ (ell + 1) ∣ topPoly ell d₁ - topPoly ell d₂ :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hmk, sub_self]))
  funext i
  have hc := X_pow_dvd_iff.mp hdvd (i.val + 1) (Nat.succ_lt_succ i.isLt)
  rw [coeff_sub, topPoly_coeff_succ, topPoly_coeff_succ, sub_eq_zero] at hc
  exact hc

private def topEquivDigits (ell : ℕ) [Fintype (Top (ZMod 3) ell)] :
    (Fin ell → ZMod 3) ≃ Top (ZMod 3) ell :=
  Equiv.ofBijective (topOfDigits ell) (by
    have hcard : Fintype.card (Top (ZMod 3) ell) = Fintype.card (Fin ell → ZMod 3) := by
      rw [← Nat.card_eq_fintype_card, top_card, ZMod.card, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
    have hinj := topOfDigits_injective ell
    refine ⟨hinj, ?_⟩
    by_contra hnot
    exact (not_lt_of_ge hcard.le)
      (Fintype.card_lt_of_injective_not_surjective (topOfDigits ell) hinj hnot))

private theorem residualTopDigit_topOfDigits (D : TernaryPoly) (ell : ℕ)
    (digits : Fin ell → ZMod 3) :
    residualTopDigit D ell (topOfDigits ell digits).val.val =
      D.coeff ell + ∑ i : Fin ell, D.coeff (ell - (i.val + 1)) * digits i := by
  have hv : (topOfDigits ell digits).val.val = truncMk (ZMod 3) ell (topPoly ell digits) :=
    IsUnit.unit_spec _
  rw [hv]
  change (D * topPoly ell digits).coeff ell = _
  unfold topPoly
  rw [mul_add, mul_one, coeff_add, Finset.mul_sum, finsetSum_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hcoeff : (D * monomial (i.val + 1) (digits i)).coeff ((ell - (i.val + 1)) + (i.val + 1)) =
      D.coeff (ell - (i.val + 1)) * digits i := by
    rw [coeff_mul_monomial]
  simpa only [Nat.sub_add_cancel (show i.val + 1 ≤ ell by omega)] using hcoeff

theorem top_residual_sum_eq (D : TernaryPoly) (ell : ℕ) [Fintype (Top (ZMod 3) ell)] :
    (∑ y : Top (ZMod 3) ell, adjacentPsi (residualTopDigit D ell y.val.val)) / (3 : ℂ) ^ ell =
      if (X : TernaryPoly) ^ ell ∣ D then adjacentPsi (D.coeff ell) else 0 := by
  have hsum :
      (∑ y : Top (ZMod 3) ell, adjacentPsi (residualTopDigit D ell y.val.val)) =
        ∑ digits : Fin ell → ZMod 3,
          adjacentPsi (D.coeff ell + ∑ i : Fin ell, D.coeff (ell - (i.val + 1)) * digits i) := by
    symm
    exact Fintype.sum_equiv (topEquivDigits ell)
      (fun digits => adjacentPsi (D.coeff ell + ∑ i : Fin ell, D.coeff (ell - (i.val + 1)) * digits i))
      (fun y => adjacentPsi (residualTopDigit D ell y.val.val))
      (fun digits => by
        change adjacentPsi (D.coeff ell + ∑ i : Fin ell, D.coeff (ell - (i.val + 1)) * digits i) =
          adjacentPsi (residualTopDigit D ell (topOfDigits ell digits).val.val)
        exact congrArg adjacentPsi (residualTopDigit_topOfDigits D ell digits).symm)
  have hcard : (Fintype.card (Fin ell → ZMod 3) : ℂ) = (3 : ℂ) ^ ell := by
    simp [Fintype.card_fun, ZMod.card]
  rw [hsum, ← hcard, reciprocal_ball_digit_average D ell adjacentPsi adjacentPsi_injective]
  have hiff : (fun i : Fin ell => D.coeff (ell - (i.val + 1))) = 0 ↔ (X : TernaryPoly) ^ ell ∣ D := by
    rw [X_pow_dvd_iff]
    constructor
    · intro h j hj
      have hi : ell - 1 - j < ell := by omega
      have h0 := congrFun h ⟨ell - 1 - j, hi⟩
      have heq : ell - (ell - 1 - j + 1) = j := by omega
      simpa only [Pi.zero_apply, heq] using h0
    · intro h
      funext i
      exact h (ell - (i.val + 1)) (by omega)
  simp only [hiff]

/-! ### 3. Principal box coefficient evaluation (raw & CRT-evaluated) -/

private theorem mem_adjacentNumerators_iff' {G A : TernaryPoly} :
    A ∈ adjacentNumerators G ↔ (∀ k, G.natDegree ≤ k → A.coeff k = 0) ∧ IsCoprime A G := by
  unfold adjacentNumerators
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, _, rfl⟩, hcop⟩
    exact ⟨fun k hk => Polynomial.ofFn_coeff_eq_zero_of_ge x hk, hcop⟩
  · rintro ⟨hdeg, hcop⟩
    refine ⟨⟨fun i => A.coeff i.val, Finset.mem_univ _, ?_⟩, hcop⟩
    ext k
    by_cases hk : k < G.natDegree
    · exact Polynomial.ofFn_coeff_eq_val_of_lt _ hk
    · exact (Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_lt hk)).trans
        (hdeg k (Nat.le_of_not_lt hk)).symm

private theorem isUnit_mk_iff_isCoprime' {G A : TernaryPoly} :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) A) ↔ IsCoprime A G := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨B, hB⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (Residue (ZMod 3) G)ˣ) : Residue (ZMod 3) G)
    have hmul : Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) (B * A - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hB, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        sub_self]
    obtain ⟨C, hC⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmul)
    refine ⟨B, -C, ?_⟩
    linear_combination hC
  · rintro ⟨B, C, hBC⟩
    have h1 : Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) (B * A + C * G) = 1 := by
      rw [hBC, map_one]
    have hG0 : Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) G = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_add, map_mul, map_mul, hG0, mul_zero, add_zero] at h1
    let a := Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) A
    let b := Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) B
    exact ⟨⟨a, b, (mul_comm a b).trans h1, h1⟩, rfl⟩

private theorem sum_units_eq_sum_adjacentNumerators_resPair {G : TernaryPoly} (hG : G.Monic)
    (A : TernaryPoly) [Fintype (Residue (ZMod 3) G)ˣ] :
    (∑ u : (Residue (ZMod 3) G)ˣ, adjacentPsi (residueCoeff G A hG u.val)) =
      ∑ H ∈ adjacentNumerators G, adjacentPsi (adjacentResPair A G H) := by
  symm
  refine Finset.sum_bij
    (fun H hH => (isUnit_mk_iff_isCoprime'.mpr (mem_adjacentNumerators_iff'.mp hH).2).unit)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro H₁ hH₁ H₂ hH₂ heq
    have hmk : Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) H₁ =
        Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) H₂ := by
      have h1 := congrArg Units.val heq
      simpa only [IsUnit.unit_spec] using h1
    have hdvd : G ∣ H₁ - H₂ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hmk, sub_self]))
    by_contra hne
    have hsub : H₁ - H₂ ≠ 0 := sub_ne_zero.mpr hne
    have hle : G.natDegree ≤ (H₁ - H₂).natDegree := natDegree_le_of_dvd hdvd hsub
    have hzero : (H₁ - H₂).coeff (H₁ - H₂).natDegree = 0 := by
      rw [coeff_sub, (mem_adjacentNumerators_iff'.mp hH₁).1 _ hle,
        (mem_adjacentNumerators_iff'.mp hH₂).1 _ hle, sub_self]
    exact leadingCoeff_ne_zero.mpr hsub (by simpa [coeff_natDegree] using hzero)
  · intro u _
    obtain ⟨B, hB⟩ := Ideal.Quotient.mk_surjective u.val
    let H := B %ₘ G
    have hmkH : Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) H = u.val := by
      rw [← hB, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (dvd_modByMonic_sub B G))
    have hcopH : IsCoprime H G := isUnit_mk_iff_isCoprime'.mp (hmkH.symm ▸ u.isUnit)
    have hdegH : ∀ k, G.natDegree ≤ k → H.coeff k = 0 := by
      intro k hk
      apply coeff_eq_zero_of_degree_lt
      refine (degree_modByMonic_lt B hG).trans_le ?_
      rw [degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk
    have hmemH : H ∈ adjacentNumerators G := mem_adjacentNumerators_iff'.mpr ⟨hdegH, hcopH⟩
    refine ⟨H, hmemH, Units.ext ?_⟩
    simpa only [IsUnit.unit_spec] using hmkH
  · intro H hH
    have hu : ((isUnit_mk_iff_isCoprime'.mpr (mem_adjacentNumerators_iff'.mp hH).2).unit :
        Residue (ZMod 3) G) = Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) H :=
      IsUnit.unit_spec _
    rw [hu]
    rfl

private theorem card_boxClass_eq {G : TernaryPoly} (hG : G.Monic) (ell : ℕ)
    [Fintype (BoxClass (ZMod 3) G ell)] :
    Fintype.card (BoxClass (ZMod 3) G ell) = adjacentTotient G * 3 ^ ell := by
  rw [← Nat.card_eq_fintype_card]
  unfold BoxClass adjacentTotient
  rw [Nat.card_congr Additive.toMul, Nat.card_prod, top_card, ZMod.card]

theorem ball_principal_coeff_raw {G : TernaryPoly} (hG : G.Monic)
    (A D : TernaryPoly) (ell : ℕ) [Fintype (BoxClass (ZMod 3) G ell)] :
    phaseCoefficient (ballBoxPhase hG A D ell adjacentPsi) 1 =
      if (X : TernaryPoly) ^ ell ∣ D then
        ((∑ H ∈ adjacentNumerators G, adjacentPsi (adjacentResPair A G H)) / (adjacentTotient G : ℂ)) * adjacentPsi (D.coeff ell)
      else 0 := by
  letI : Fintype (Residue (ZMod 3) G) := HayesCharacterEstimates.residueFintype G hG.ne_zero
  letI : Fintype (Residue (ZMod 3) G)ˣ := Fintype.ofFinite _
  let eTop : Truncated (ZMod 3) ell ≃ (Fin (ell + 1) → ZMod 3) := by
    change AdjoinRoot ((X : (ZMod 3)[X]) ^ (ell + 1)) ≃ _
    simpa only [natDegree_X_pow] using
      (AdjoinRoot.powerBasisAux' (monic_X_pow (R := ZMod 3) (ell + 1))).equivFun.toEquiv
  letI : Finite (Truncated (ZMod 3) ell) := Finite.of_injective eTop eTop.injective
  letI : Finite (Top (ZMod 3) ell) := Finite.of_injective
    (fun u : Top (ZMod 3) ell => u.val.val) (fun _ _ h => Subtype.ext (Units.ext h))
  letI : Fintype (Top (ZMod 3) ell) := Fintype.ofFinite _
  rw [ball_principal_phase_product hG A D ell adjacentPsi, card_boxClass_eq hG ell,
    Nat.cast_mul, Nat.cast_pow, show ((3 : ℕ) : ℂ) = 3 by norm_num,
    mul_div_mul_comm, top_residual_sum_eq D ell, sum_units_eq_sum_adjacentNumerators_resPair hG A]
  by_cases hD : (X : TernaryPoly) ^ ell ∣ D
  · rw [ite_eq_left hD, ite_eq_left hD]
  · rw [ite_eq_right hD, ite_eq_right hD, mul_zero]

theorem adjacent_numerator_resPair_sum_eval {G A : TernaryPoly} (hG : G.Monic) (hcop : IsCoprime A G) :
    (∑ H ∈ adjacentNumerators G, adjacentPsi (adjacentResPair A G H)) =
      if Squarefree G then (-1 : ℂ) ^ (normalizedFactors G).toFinset.card else 0 := by
  letI : Fintype (Residue (ZMod 3) G) := HayesCharacterEstimates.residueFintype G hG.ne_zero
  letI : Fintype (Residue (ZMod 3) G)ˣ := Fintype.ofFinite _
  rw [← sum_units_eq_sum_adjacentNumerators_resPair hG A]
  by_cases hsq : Squarefree G
  · rw [ite_eq_left hsq]
    let T := (normalizedFactors G).toFinset
    have hT : ∀ P ∈ T, P.Monic ∧ Irreducible P := by
      intro P hP
      obtain ⟨hPi, hPm, _⟩ := (Polynomial.mem_normalizedFactors_iff hG.ne_zero).mp
        (Multiset.mem_toFinset.mp hP)
      exact ⟨hPm, hPi⟩
    have hGeq : (∏ P ∈ T, P) = G := prod_normalizedFactors_toFinset_of_squarefree hG hsq
    have hsr : ∀ (H : TernaryPoly) (hH : H.Monic) [ft : Fintype (Residue (ZMod 3) H)ˣ],
        (∏ P ∈ T, P) = H →
        (∑ u : (Residue (ZMod 3) H)ˣ, adjacentPsi (residueCoeff H A hH u.val)) =
          ∏ P ∈ T, if P ∣ A then ((3 : ℂ) ^ P.natDegree - 1) else -1 := by
      intro H hH ft hEq
      subst hEq
      exact adjacent_squarefree_ramanujan_sum T hT A adjacentPsi adjacentPsi_ne_one
    rw [hsr G hG hGeq]
    have hneg : ∀ P ∈ T, ¬ P ∣ A := by
      intro P hP hPA
      obtain ⟨hPi, _, hPG⟩ := (Polynomial.mem_normalizedFactors_iff hG.ne_zero).mp
        (Multiset.mem_toFinset.mp hP)
      obtain ⟨u, v, huv⟩ := hcop
      have h1 : P ∣ 1 := by
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right hPA u) (dvd_mul_of_dvd_right hPG v)
      exact hPi.not_isUnit (isUnit_of_dvd_one h1)
    calc
      (∏ P ∈ T, if P ∣ A then ((3 : ℂ) ^ P.natDegree - 1) else -1) =
          ∏ _P ∈ T, (-1 : ℂ) := by
        apply Finset.prod_congr rfl
        intro P hP
        rw [ite_eq_right (hneg P hP)]
      _ = (-1 : ℂ) ^ T.card := Finset.prod_const _
  · rw [ite_eq_right hsq]
    exact adjacent_nonsquarefree_ramanujan_zero hG hsq hcop adjacentPsi adjacentPsi_ne_one

/-! ### 4. Reflection bijection (including the modulus-one ball `(0, 1)`) -/

private theorem mem_adjacentNumerators_natDegree_le {G A : TernaryPoly} (hA : A ∈ adjacentNumerators G) :
    A.natDegree ≤ G.natDegree := by
  by_cases h0 : A = 0
  · simp [h0]
  · by_contra! hgt
    have hc := (mem_adjacentNumerators_iff'.mp hA).1 A.natDegree (le_of_lt hgt)
    exact leadingCoeff_ne_zero.mpr h0 (by simpa [coeff_natDegree] using hc)

private theorem reducedFraction_reflect_props {B : ℕ} (AG : AdjacentReducedFraction B) :
    let A := AG.val.1
    let G := AG.val.2
    let d := G.natDegree
    let U := A.reflect d
    let V := G.reflect d
    d ≤ B ∧ V.coeff 0 = 1 ∧ U.coeff 0 = 0 ∧
      U.natDegree ≤ d ∧ V.natDegree ≤ d ∧
      max U.natDegree V.natDegree = d ∧
      IsCoprime U V ∧ U.reflect d = A ∧ V.reflect d = G := by
  obtain ⟨hGm, hGd, hAmem⟩ := AG.property
  let A := AG.val.1
  let G := AG.val.2
  let d := G.natDegree
  let U := A.reflect d
  let V := G.reflect d
  have hAdeg : A.natDegree ≤ d := mem_adjacentNumerators_natDegree_le hAmem
  have hcop : IsCoprime A G := (mem_adjacentNumerators_iff'.mp hAmem).2
  have hV0 : V.coeff 0 = 1 := by
    dsimp [V, d]
    rw [coeff_reflect, revAt_zero, coeff_natDegree, hGm.leadingCoeff]
  have hU0 : U.coeff 0 = 0 := by
    dsimp [U, d]
    rw [coeff_reflect, revAt_zero]
    exact (mem_adjacentNumerators_iff'.mp hAmem).1 d le_rfl
  have hUdeg : U.natDegree ≤ d :=
    (natDegree_reflect_le (p := A) (N := d)).trans (max_le le_rfl hAdeg)
  have hVdeg : V.natDegree ≤ d :=
    (natDegree_reflect_le (p := G) (N := d)).trans (max_le le_rfl le_rfl)
  have hmax : max U.natDegree V.natDegree = d := by
    apply le_antisymm (max_le hUdeg hVdeg)
    by_cases hd0 : d = 0
    · omega
    · have hnz : A.coeff 0 ≠ 0 ∨ G.coeff 0 ≠ 0 := by
        by_contra h
        push Not at h
        obtain ⟨u, v, huv⟩ := hcop
        have h0 := congrArg (fun p : TernaryPoly => p.coeff 0) huv
        simp [mul_coeff_zero, h.1, h.2] at h0
      rcases hnz with hA0 | hG0
      · have hUd : U.coeff d ≠ 0 := by
          dsimp [U]
          rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
          exact hA0
        exact (le_natDegree_of_ne_zero hUd).trans (le_max_left _ _)
      · have hVd : V.coeff d ≠ 0 := by
          dsimp [V]
          rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
          exact hG0
        exact (le_natDegree_of_ne_zero hVd).trans (le_max_right _ _)
  have hUVcop : IsCoprime U V := by
    have hmaxAG : max A.natDegree G.natDegree = d := max_eq_right hAdeg
    have hrc := reflect_center_coprime hGm.ne_zero hcop
    rwa [hmaxAG] at hrc
  exact ⟨hGd, hV0, hU0, hUdeg, hVdeg, hmax, hUVcop, reflect_reflect, reflect_reflect⟩

private theorem ballCenter_to_reducedFraction {B : ℕ} {S U V : TernaryPoly}
    (hc : BallCenter B S U V) :
    let d := max U.natDegree V.natDegree
    (V.reflect d).Monic ∧ (V.reflect d).natDegree ≤ B ∧
      U.reflect d ∈ adjacentNumerators (V.reflect d) := by
  obtain ⟨hdB, hV0, hU0, hUV, _⟩ := hc
  let d := max U.natDegree V.natDegree
  obtain ⟨hGm, hGdeg⟩ := reflect_center_denominator V d hV0 (le_max_right _ _)
  have hVne : V ≠ 0 := fun h => by simp [h] at hV0
  have hcop : IsCoprime (U.reflect d) (V.reflect d) := reflect_center_coprime hVne hUV
  have hUdeg : (U.reflect d).natDegree ≤ d :=
    (natDegree_reflect_le (p := U) (N := d)).trans (max_le le_rfl (le_max_left _ _))
  have hcoeff : ∀ k, (V.reflect d).natDegree ≤ k → (U.reflect d).coeff k = 0 := by
    intro k hk
    rw [hGdeg] at hk
    by_cases hkd : k = d
    · subst hkd
      rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, hU0]
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hUdeg (by omega))
  exact ⟨hGm, hGdeg ▸ hdB, mem_adjacentNumerators_iff'.mpr ⟨hcoeff, hcop⟩⟩

private def centerJetFull (n : ℕ) (AG : AdjacentReducedFraction (adjacentCutoff n)) : TernaryPoly :=
  let d := AG.val.2.natDegree
  if d = 0 then 0
  else Classical.choose
    (reciprocal_center_jet_exists (AG.val.2.reflect d) (AG.val.1.reflect d) (n + 2)
      (reducedFraction_reflect_props AG).2.1)

private theorem centerJetFull_dvd (n : ℕ) (AG : AdjacentReducedFraction (adjacentCutoff n)) :
    let d := AG.val.2.natDegree
    (X : TernaryPoly) ^ (n + 2) ∣
      AG.val.2.reflect d * centerJetFull n AG - AG.val.1.reflect d := by
  let d := AG.val.2.natDegree
  have hp := reducedFraction_reflect_props AG
  unfold centerJetFull
  dsimp only
  by_cases hd0 : d = 0
  · rw [ite_eq_left hd0, mul_zero, zero_sub]
    have hU0 : AG.val.1.reflect d = 0 := by
      have hdeg0 : (AG.val.1.reflect d).natDegree ≤ 0 := by
        have h1 : (AG.val.1.reflect d).natDegree ≤ d := hp.2.2.2.1
        omega
      rw [eq_C_of_natDegree_le_zero hdeg0, hp.2.2.1, map_zero]
    rw [hU0, neg_zero]
    exact dvd_zero _
  · rw [ite_eq_right hd0]
    exact (Classical.choose_spec
      (reciprocal_center_jet_exists (AG.val.2.reflect d) (AG.val.1.reflect d) (n + 2) hp.2.1)).2

private theorem centerJetFull_coeff_zero (n : ℕ) (AG : AdjacentReducedFraction (adjacentCutoff n)) :
    (centerJetFull n AG).coeff 0 = 0 := by
  have hp := reducedFraction_reflect_props AG
  have h0 := X_pow_dvd_iff.mp (centerJetFull_dvd n AG) 0 (by omega)
  simpa [coeff_sub, mul_coeff_zero, hp.2.1, hp.2.2.1] using h0

private def centerVec (n : ℕ) (AG : AdjacentReducedFraction (adjacentCutoff n)) : AdjacentVectors n :=
  fun j => (centerJetFull n AG).coeff (j.val + 1)

private theorem centerVec_poly_sub_dvd (n : ℕ) (AG : AdjacentReducedFraction (adjacentCutoff n)) :
    (X : TernaryPoly) ^ (n + 1) ∣
      X * adjacentPolynomial (centerVec n AG) - centerJetFull n AG := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub]
  cases j with
  | zero =>
    rw [coeff_X_mul_zero, centerJetFull_coeff_zero, sub_self]
  | succ r =>
    rw [coeff_X_mul, adjacentPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega)]
    simp [centerVec]

private theorem centerVec_jet_dvd (n : ℕ) (AG : AdjacentReducedFraction (adjacentCutoff n)) :
    let d := AG.val.2.natDegree
    (X : TernaryPoly) ^ (n + 1) ∣
      AG.val.2.reflect d * (X * adjacentPolynomial (centerVec n AG)) - AG.val.1.reflect d := by
  have h1 := (centerVec_poly_sub_dvd n AG).mul_left (AG.val.2.reflect AG.val.2.natDegree)
  have h2 := (pow_dvd_pow (X : TernaryPoly) (Nat.le_succ (n + 1))).trans (centerJetFull_dvd n AG)
  convert h1.add h2 using 1
  ring

private theorem centerVec_ballCenter {n : ℕ} (hn : 180 ≤ n)
    (AG : AdjacentReducedFraction (adjacentCutoff n)) :
    let d := AG.val.2.natDegree
    BallCenter (adjacentCutoff n) (X * adjacentPolynomial (centerVec n AG))
      (AG.val.1.reflect d) (AG.val.2.reflect d) := by
  have hp := reducedFraction_reflect_props AG
  refine ⟨?_, hp.2.1, hp.2.2.1, hp.2.2.2.2.2.2.1, ?_⟩
  · rw [hp.2.2.2.2.2.1]; exact hp.1
  · unfold inApproximationBall
    rw [hp.2.2.2.2.2.1]
    have hle : adjacentCutoff n + AG.val.2.natDegree + 1 ≤ n + 1 := by
      have : AG.val.2.natDegree ≤ adjacentCutoff n := hp.1
      unfold adjacentCutoff at *; omega
    exact (pow_dvd_pow (X : TernaryPoly) hle).trans (centerVec_jet_dvd n AG)

private theorem sameLowDigits_X_pow_n_dvd {n : ℕ} {a b : AdjacentVectors n}
    (h : adjacentSameLowDigits a b) :
    (X : TernaryPoly) ^ n ∣ X * adjacentPolynomial a - X * adjacentPolynomial b := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub]
  cases j with
  | zero => rw [coeff_X_mul_zero, coeff_X_mul_zero, sub_self]
  | succ r =>
    have hr : r < n := by omega
    have hr' : r < n - 1 := by omega
    have he : a ⟨r, hr⟩ = b ⟨r, hr⟩ := h ⟨r, hr⟩ hr'
    rw [coeff_X_mul, coeff_X_mul, adjacentPolynomial, adjacentPolynomial,
      Polynomial.ofFn_coeff_eq_val_of_lt a hr,
      Polynomial.ofFn_coeff_eq_val_of_lt b hr,
      he, sub_self]

private theorem reducedFraction_eq_of_ballCenter_same {n : ℕ}
    {S : TernaryPoly} {AG₁ AG₂ : AdjacentReducedFraction (adjacentCutoff n)}
    (h1 : BallCenter (adjacentCutoff n) S
      (AG₁.val.1.reflect AG₁.val.2.natDegree) (AG₁.val.2.reflect AG₁.val.2.natDegree))
    (h2 : BallCenter (adjacentCutoff n) S
      (AG₂.val.1.reflect AG₂.val.2.natDegree) (AG₂.val.2.reflect AG₂.val.2.natDegree))
    (hS0 : S.coeff 0 = 0) : AG₁ = AG₂ := by
  obtain ⟨c, _, huniq⟩ := ball_partition (adjacentCutoff n) S hS0
  have hpair :=
    (huniq (AG₁.val.1.reflect AG₁.val.2.natDegree, AG₁.val.2.reflect AG₁.val.2.natDegree) h1).trans
    (huniq (AG₂.val.1.reflect AG₂.val.2.natDegree, AG₂.val.2.reflect AG₂.val.2.natDegree) h2).symm
  have hUeq : AG₁.val.1.reflect AG₁.val.2.natDegree = AG₂.val.1.reflect AG₂.val.2.natDegree :=
    congrArg Prod.fst hpair
  have hVeq : AG₁.val.2.reflect AG₁.val.2.natDegree = AG₂.val.2.reflect AG₂.val.2.natDegree :=
    congrArg Prod.snd hpair
  have hp1 := reducedFraction_reflect_props AG₁
  have hp2 := reducedFraction_reflect_props AG₂
  have hdeq : AG₁.val.2.natDegree = AG₂.val.2.natDegree := by
    calc
      AG₁.val.2.natDegree = max (AG₁.val.1.reflect AG₁.val.2.natDegree).natDegree
          (AG₁.val.2.reflect AG₁.val.2.natDegree).natDegree := hp1.2.2.2.2.2.1.symm
      _ = max (AG₂.val.1.reflect AG₂.val.2.natDegree).natDegree
          (AG₂.val.2.reflect AG₂.val.2.natDegree).natDegree := by rw [hUeq, hVeq]
      _ = AG₂.val.2.natDegree := hp2.2.2.2.2.2.1
  apply Subtype.ext
  apply Prod.ext
  · calc
      AG₁.val.1 = (AG₁.val.1.reflect AG₁.val.2.natDegree).reflect AG₁.val.2.natDegree :=
        hp1.2.2.2.2.2.2.2.1.symm
      _ = (AG₂.val.1.reflect AG₂.val.2.natDegree).reflect AG₂.val.2.natDegree := by rw [hUeq, hdeq]
      _ = AG₂.val.1 := hp2.2.2.2.2.2.2.2.1
  · calc
      AG₁.val.2 = (AG₁.val.2.reflect AG₁.val.2.natDegree).reflect AG₁.val.2.natDegree :=
        hp1.2.2.2.2.2.2.2.2.symm
      _ = (AG₂.val.2.reflect AG₂.val.2.natDegree).reflect AG₂.val.2.natDegree := by rw [hVeq, hdeq]
      _ = AG₂.val.2 := hp2.2.2.2.2.2.2.2.2

private def adjacentCenter {n : ℕ} (hn : 180 ≤ n) :
    AdjacentReducedFraction (adjacentCutoff n) ↪ AddChar (AdjacentVectors n) ℂ where
  toFun AG := adjacentCharacter n (centerVec n AG)
  inj' AG₁ AG₂ h := by
    have hvec : centerVec n AG₁ = centerVec n AG₂ := (adjacentCharacter n).injective h
    have hb2 := centerVec_ballCenter hn AG₂
    rw [← hvec] at hb2
    exact reducedFraction_eq_of_ballCenter_same (centerVec_ballCenter hn AG₁) hb2 (by simp)

private theorem adjacentCenter_apply {n : ℕ} (hn : 180 ≤ n) (AG : AdjacentReducedFraction (adjacentCutoff n)) :
    adjacentCenter hn AG = adjacentCharacter n (centerVec n AG) := rfl

private theorem adjacentPsi_norm_eq_one (a : ZMod 3) : ‖adjacentPsi a‖ = 1 := by
  have h3 : a + (a + a) = 0 := by
    have hchar : (3 : ZMod 3) = 0 := by decide
    calc
      a + (a + a) = (3 : ZMod 3) * a := by ring
      _ = 0 := by rw [hchar, zero_mul]
  have hcube : adjacentPsi a ^ 3 = 1 := by
    rw [pow_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, h3, AddChar.map_zero_eq_one]
  have hncube : ‖adjacentPsi a‖ ^ 3 = 1 := by rw [← norm_pow, hcube, norm_one]
  nlinarith [norm_nonneg (adjacentPsi a), sq_nonneg (‖adjacentPsi a‖ - 1)]

/-! ### 5. Exact monic-shift phase `adjacentResPair A G (X ^ m)` and centered-phase restoration -/

private theorem reflect_X_pow_self (n : ℕ) : (X ^ n : TernaryPoly).reflect n = 1 := by
  ext k
  by_cases hk : k ≤ n
  · rw [coeff_reflect, revAt_le hk, coeff_X_pow, coeff_one]
    by_cases h0 : k = 0
    · subst h0; simp
    · rw [ite_eq_right h0, ite_eq_right (by omega)]
  · have hdeg : ((X ^ n : TernaryPoly).reflect n).natDegree ≤ n :=
      (natDegree_reflect_le (p := (X ^ n : TernaryPoly)) (N := n)).trans
        (max_le le_rfl (by simp))
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)),
      coeff_one, ite_eq_right (by omega)]

private theorem reflect_X_pow_pred {n : ℕ} (hn : 2 ≤ n) :
    (X ^ (n - 1) : TernaryPoly).reflect n = X := by
  ext k
  by_cases hk : k ≤ n
  · rw [coeff_reflect, revAt_le hk, coeff_X_pow, coeff_X]
    by_cases h1 : k = 1
    · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hdeg : ((X ^ (n - 1) : TernaryPoly).reflect n).natDegree ≤ n :=
      (natDegree_reflect_le (p := (X ^ (n - 1) : TernaryPoly)) (N := n)).trans
        (max_le le_rfl (by rw [natDegree_X_pow]; omega))
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)),
      coeff_X, ite_eq_right (by omega)]

private theorem center_jet_coeff_eq_resPair_X_pow {B m : ℕ}
    (AG : AdjacentReducedFraction B) (C : TernaryPoly)
    (hC0 : AG.val.2.natDegree = 0 → C = 0)
    (hC : (X : TernaryPoly) ^ (m + 2) ∣
      AG.val.2.reflect AG.val.2.natDegree * C - AG.val.1.reflect AG.val.2.natDegree) :
    C.coeff (m + 1) = adjacentResPair AG.val.1 AG.val.2 (X ^ m) := by
  let A := AG.val.1
  let G := AG.val.2
  let d := G.natDegree
  have hp := reducedFraction_reflect_props AG
  by_cases hd0 : d = 0
  · have hCz : C = 0 := hC0 hd0
    have hAz : A = 0 := by
      have hdeg : A.natDegree ≤ 0 := by
        have h1 : A.natDegree ≤ d := mem_adjacentNumerators_natDegree_le AG.property.2.2
        omega
      have hA0 : A.coeff 0 = 0 :=
        (mem_adjacentNumerators_iff'.mp AG.property.2.2).1 0 (by change d ≤ 0; omega)
      rw [eq_C_of_natDegree_le_zero hdeg, hA0, map_zero]
    rw [hCz]
    change (0 : TernaryPoly).coeff (m + 1) = ((A * X ^ m) %ₘ G).coeff (G.natDegree - 1)
    rw [hAz]
    simp
  · have hGmon : G.Monic := AG.property.1
    have hAdeg : A.natDegree ≤ d := mem_adjacentNumerators_natDegree_le AG.property.2.2
    have hPdeg : (X ^ m : TernaryPoly).natDegree = m := natDegree_X_pow m
    have hQdeg : ((A * X ^ m) /ₘ G).natDegree ≤ m := by
      rw [natDegree_divByMonic _ hGmon]
      have hm := natDegree_mul_le (p := A) (q := (X ^ m : TernaryPoly))
      rw [hPdeg] at hm
      dsimp [d] at *; omega
    have hRlt : ((A * X ^ m) %ₘ G).degree < (d : WithBot ℕ) := by
      simpa only [degree_eq_natDegree hGmon.ne_zero] using degree_modByMonic_lt (A * X ^ m) hGmon
    have hdiv : A * X ^ m = ((A * X ^ m) /ₘ G) * G + (A * X ^ m) %ₘ G := by
      simpa only [add_comm, mul_comm] using (modByMonic_add_div (A * X ^ m) G).symm
    have hrev : (X ^ m : TernaryPoly).reverse = 1 := by
      unfold Polynomial.reverse
      rw [hPdeg]
      exact reflect_X_pow_self m
    have hjet := reciprocal_center_jet_phase A G (X ^ m) ((A * X ^ m) /ₘ G) ((A * X ^ m) %ₘ G)
      C d m (Nat.pos_of_ne_zero hd0) hAdeg le_rfl hPdeg hQdeg hp.2.1 hRlt hdiv hC
    simpa only [hrev, mul_one, adjacentResPair] using hjet

theorem centered_phase_sum_eq_mul_reverse {n : ℕ} (hn : 2 ≤ n)
    (C F : TernaryPoly) (hF : F ∈ monics (ZMod 3) n) :
    (C * F.reverse).coeff (n + 1) =
      C.coeff (n + 1) + C.coeff n + ∑ j : Fin n, C.coeff (j.val + 1) * adjacentTarget n F j := by
  obtain ⟨hFm, hFd⟩ := mem_monics_iff.mp hF
  let R₀ : TernaryPoly := F - X ^ n - X ^ (n - 1)
  have hFsplit : F = X ^ n + X ^ (n - 1) + R₀ := by dsimp [R₀]; ring
  have hR₀_ge : ∀ k, n ≤ k → R₀.coeff k = 0 := by
    intro k hk
    dsimp [R₀]
    rw [coeff_sub, coeff_sub, coeff_X_pow, coeff_X_pow]
    by_cases hkn : k = n
    · rw [hkn]
      have hFn : F.coeff n = 1 := by simpa only [hFd] using hFm.coeff_natDegree
      rw [hFn, ite_eq_left rfl, ite_eq_right (by omega), sub_self, zero_sub, neg_zero]
    · have hFk : F.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hFd]; omega)
      rw [hFk, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]
  have hR₀_deg : R₀.natDegree ≤ n := by
    by_cases h0 : R₀ = 0
    · simp [h0]
    · by_contra! hgt
      exact leadingCoeff_ne_zero.mpr h0
        (by simpa [coeff_natDegree] using hR₀_ge R₀.natDegree (le_of_lt hgt))
  have hrev : F.reverse = 1 + X + R₀.reflect n := by
    unfold Polynomial.reverse
    rw [hFd, hFsplit, reflect_add, reflect_add, reflect_X_pow_self n, reflect_X_pow_pred hn]
  have hmul : C * F.reverse = C + C * X + C * R₀.reflect n := by rw [hrev]; ring
  rw [hmul, coeff_add, coeff_add, coeff_mul_X]
  congr 1
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  have hdeg_ref : (R₀.reflect n).natDegree ≤ n :=
    (natDegree_reflect_le (p := R₀) (N := n)).trans (max_le le_rfl hR₀_deg)
  have h0term : (R₀.reflect n).coeff (n + 1 - 0) = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_ref (by omega))
  rw [h0term, mul_zero, add_zero, Finset.sum_range_succ]
  have hnterm : (R₀.reflect n).coeff (n + 1 - (n + 1)) = 0 := by
    rw [Nat.sub_self, coeff_reflect, revAt_zero]
    exact hR₀_ge n le_rfl
  rw [hnterm, mul_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hidx : n + 1 - (j.val + 1) = n - j.val := by omega
  rw [hidx, coeff_reflect, revAt_le (Nat.sub_le n j.val),
    show n - (n - j.val) = j.val by omega]
  rfl

/-! ### 6. Per-frequency decomposition and `adjacent_step1_principal_support` -/

private structure FreqBallData (n : ℕ) (χ : AddChar (AdjacentVectors n) ℂ) where
  U : TernaryPoly
  V : TernaryPoly
  C : TernaryPoly
  D : TernaryPoly
  hBall : BallCenter (adjacentCutoff n) (X * adjacentPolynomial ((adjacentCharacter n).symm χ)) U V
  hC : (X : TernaryPoly) ^ (n + 2) ∣ V * C - U
  hC0 : max U.natDegree V.natDegree = 0 → C = 0
  hSD : X * adjacentPolynomial ((adjacentCharacter n).symm χ) =
    C + X ^ (adjacentCutoff n + max U.natDegree V.natDegree + 1) * D

private def mkFreqBallData {n : ℕ} (hn : 180 ≤ n) (χ : AddChar (AdjacentVectors n) ℂ) :
    FreqBallData n χ := by
  let S := X * adjacentPolynomial ((adjacentCharacter n).symm χ)
  have hS0 : S.coeff 0 = 0 := by simp [S]
  let UV := Classical.choose (ball_partition (adjacentCutoff n) S hS0)
  have hBall : BallCenter (adjacentCutoff n) S UV.1 UV.2 :=
    (Classical.choose_spec (ball_partition (adjacentCutoff n) S hS0)).1
  let d := max UV.1.natDegree UV.2.natDegree
  have hV0 : UV.2.coeff 0 = 1 := hBall.2.1
  have hU0 : UV.1.coeff 0 = 0 := hBall.2.2.1
  let C : TernaryPoly :=
    if d = 0 then 0 else Classical.choose (reciprocal_center_jet_exists UV.2 UV.1 (n + 2) hV0)
  have hC : (X : TernaryPoly) ^ (n + 2) ∣ UV.2 * C - UV.1 := by
    by_cases hd0 : d = 0
    · dsimp [C]
      rw [ite_eq_left hd0, mul_zero, zero_sub]
      have hUdeg0 : UV.1.natDegree ≤ 0 := by
        have := le_max_left UV.1.natDegree UV.2.natDegree
        dsimp [d] at hd0; omega
      have hUzero : UV.1 = 0 := by rw [eq_C_of_natDegree_le_zero hUdeg0, hU0, map_zero]
      rw [hUzero, neg_zero]
      exact dvd_zero _
    · dsimp [C]
      rw [ite_eq_right hd0]
      exact (Classical.choose_spec (reciprocal_center_jet_exists UV.2 UV.1 (n + 2) hV0)).2
  have hC0 : d = 0 → C = 0 := fun hd0 => by dsimp [C]; rw [ite_eq_left hd0]
  let k := adjacentCutoff n + d + 1
  have hk_le : k ≤ n + 2 := by
    have hdB : d ≤ adjacentCutoff n := hBall.1
    dsimp [k, adjacentCutoff] at *; omega
  have hSC : (X : TernaryPoly) ^ k ∣ S - C :=
    reciprocal_ball_center_precision UV.2 S C UV.1 k hV0 hBall.2.2.2.2
      ((pow_dvd_pow (X : TernaryPoly) hk_le).trans hC)
  let D := Classical.choose hSC
  have hSD : S = C + X ^ k * D := by
    have h := Classical.choose_spec hSC
    linear_combination h
  exact ⟨UV.1, UV.2, C, D, hBall, hC, hC0, hSD⟩

private def adjacentUpperDef {n : ℕ} (hn : 180 ≤ n) (χ : AddChar (AdjacentVectors n) ℂ) : ℂ :=
  let bd := mkFreqBallData hn χ
  let S := X * adjacentPolynomial ((adjacentCharacter n).symm χ)
  let d := max bd.U.natDegree bd.V.natDegree
  let ell := n - (adjacentCutoff n + d)
  let hG : (bd.V.reflect d).Monic :=
    (reflect_center_denominator bd.V d bd.hBall.2.1 (le_max_right _ _)).1
  letI := adjacentBoxFintype hG ell
  adjacentPsi (-(S.coeff (n + 1))) *
    (phaseCoefficient (ballBoxPhase hG (bd.U.reflect d) bd.D ell adjacentPsi) 1 * (3 : ℂ) ^ n)

private def adjacentLowerDef {n : ℕ} (hn : 180 ≤ n) (χ : AddChar (AdjacentVectors n) ℂ) : ℂ :=
  let bd := mkFreqBallData hn χ
  let S := X * adjacentPolynomial ((adjacentCharacter n).symm χ)
  let d := max bd.U.natDegree bd.V.natDegree
  let ell := (n - 1) - (adjacentCutoff n + d)
  let hG : (bd.V.reflect d).Monic :=
    (reflect_center_denominator bd.V d bd.hBall.2.1 (le_max_right _ _)).1
  letI := adjacentBoxFintype hG ell
  adjacentPsi (-(S.coeff n)) *
    (phaseCoefficient (ballBoxPhase hG (bd.U.reflect d) bd.D ell adjacentPsi) 1 * (3 : ℂ) ^ (n - 1))

private theorem coeff_X_mul_adjacentPolynomial_ge {n : ℕ} (s : AdjacentVectors n) {r : ℕ} (hr : n + 1 ≤ r) :
    (X * adjacentPolynomial s).coeff r = 0 := by
  cases r with
  | zero => omega
  | succ m =>
    rw [coeff_X_mul, adjacentPolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge s (by omega)]

/-- Existence of the principal spectrum. -/
theorem adjacent_step1_principal_support (n : ℕ) (hn : 180 ≤ n) :
    Nonempty (AdjacentPrincipalSpectrum n) := by
  let B := adjacentCutoff n
  refine ⟨{
    psi := adjacentPsi
    psi_nontrivial := adjacentPsi_ne_one
    character := adjacentCharacter n
    character_apply := adjacentCharacter_apply n
    upper := adjacentUpperDef hn
    lower := adjacentLowerDef hn
    center := adjacentCenter hn
    center_jet := fun AG => by
      dsimp only
      rw [adjacentCenter_apply, (adjacentCharacter n).symm_apply_apply]
      exact centerVec_jet_dvd n AG
    box_coefficient := fun χ m hm => by
      let bd := mkFreqBallData hn χ
      let d := max bd.U.natDegree bd.V.natDegree
      let hG : (bd.V.reflect d).Monic :=
        (reflect_center_denominator bd.V d bd.hBall.2.1 (le_max_right _ _)).1
      refine ⟨bd.U, bd.V, bd.C, bd.D, bd.hBall,
        (pow_dvd_pow (X : TernaryPoly) (show m + 2 ≤ n + 2 by omega)).trans bd.hC, bd.hSD, hG, ?_⟩
      rcases hm with rfl | rfl
      · rw [ite_eq_left rfl]; rfl
      · rw [ite_eq_right (by omega), show n - 1 + 1 = n by omega]; rfl
    upper_off_centers := fun χ hnot => by
      by_contra hne
      let s := (adjacentCharacter n).symm χ
      let S := X * adjacentPolynomial s
      let bd := mkFreqBallData hn χ
      let d := max bd.U.natDegree bd.V.natDegree
      let k := B + d + 1
      let ell := n - (B + d)
      have hB_le : B + d ≤ n - 1 := by
        have hdB : d ≤ B := bd.hBall.1
        dsimp [B, adjacentCutoff] at *; omega
      have hkl : k + ell = n + 1 := by dsimp [k, ell]; omega
      have hG : (bd.V.reflect d).Monic :=
        (reflect_center_denominator bd.V d bd.hBall.2.1 (le_max_right _ _)).1
      letI := adjacentBoxFintype hG ell
      have heval := ball_principal_coeff_raw hG (bd.U.reflect d) bd.D ell
      have hD_dvd : (X : TernaryPoly) ^ ell ∣ bd.D := by
        by_contra hnd
        rw [ite_eq_right hnd] at heval
        apply hne
        change adjacentPsi (-(S.coeff (n + 1))) *
          (phaseCoefficient (ballBoxPhase hG (bd.U.reflect d) bd.D ell adjacentPsi) 1 * (3 : ℂ) ^ n) = 0
        rw [heval, zero_mul, mul_zero]
      have hSC : (X : TernaryPoly) ^ (n + 1) ∣ S - bd.C := by
        have hsub : S - bd.C = X ^ k * bd.D := by linear_combination bd.hSD
        rw [hsub, ← hkl, pow_add]
        exact mul_dvd_mul_left (X ^ k) hD_dvd
      have hVSU : (X : TernaryPoly) ^ (n + 1) ∣ bd.V * S - bd.U := by
        have h1 := hSC.mul_left bd.V
        have h2 := (pow_dvd_pow (X : TernaryPoly) (Nat.le_succ (n + 1))).trans bd.hC
        convert h1.add h2 using 1
        ring
      have hrf := ballCenter_to_reducedFraction bd.hBall
      let AG : AdjacentReducedFraction (adjacentCutoff n) :=
        ⟨(bd.U.reflect d, bd.V.reflect d), hrf.1, hrf.2.1, hrf.2.2⟩
      have hAG_deg : AG.val.2.natDegree = d :=
        (reflect_center_denominator bd.V d bd.hBall.2.1 (le_max_right _ _)).2
      have hAG_Uref : AG.val.1.reflect AG.val.2.natDegree = bd.U := by
        rw [hAG_deg]; exact reflect_reflect
      have hAG_Vref : AG.val.2.reflect AG.val.2.natDegree = bd.V := by
        rw [hAG_deg]; exact reflect_reflect
      let S₀ := X * adjacentPolynomial (centerVec n AG)
      have hVS₀U : (X : TernaryPoly) ^ (n + 1) ∣ bd.V * S₀ - bd.U := by
        have hj := centerVec_jet_dvd n AG
        dsimp only at hj
        rwa [hAG_Uref, hAG_Vref] at hj
      have hSS₀ : (X : TernaryPoly) ^ (n + 1) ∣ S - S₀ :=
        reciprocal_ball_center_precision bd.V S S₀ bd.U (n + 1) bd.hBall.2.1 hVSU hVS₀U
      have hSeq : S = S₀ := by
        ext r
        by_cases hr : r < n + 1
        · exact sub_eq_zero.mp (by simpa [coeff_sub] using X_pow_dvd_iff.mp hSS₀ r hr)
        · rw [coeff_X_mul_adjacentPolynomial_ge s (Nat.le_of_not_lt hr),
            coeff_X_mul_adjacentPolynomial_ge (centerVec n AG) (Nat.le_of_not_lt hr)]
      have hseq : s = centerVec n AG := by
        funext j
        have hc := congrArg (fun p : TernaryPoly => p.coeff (j.val + 1)) hSeq
        dsimp [S, S₀, adjacentPolynomial] at hc
        rwa [coeff_X_mul, coeff_X_mul,
          Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt,
          Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt] at hc
      apply hnot
      refine ⟨AG, ?_⟩
      change adjacentCharacter n (centerVec n AG) = χ
      rw [← hseq]
      exact (adjacentCharacter n).apply_symm_apply χ
    upper_at_center := fun AG => by
      let A := AG.val.1
      let G := AG.val.2
      let d := G.natDegree
      let χ := adjacentCenter hn AG
      let bd := mkFreqBallData hn χ
      let S := X * adjacentPolynomial ((adjacentCharacter n).symm χ)
      have hsymm : (adjacentCharacter n).symm χ = centerVec n AG := (adjacentCharacter n).symm_apply_apply _
      have hS_eq : S = X * adjacentPolynomial (centerVec n AG) := by dsimp [S]; rw [hsymm]
      have hS0 : S.coeff 0 = 0 := by simp [S]
      have hb_ag : BallCenter (adjacentCutoff n) S (A.reflect d) (G.reflect d) := by
        rw [hS_eq]; exact centerVec_ballCenter hn AG
      obtain ⟨c, _, huniq⟩ := ball_partition (adjacentCutoff n) S hS0
      have hUVeq : (bd.U, bd.V) = (A.reflect d, G.reflect d) :=
        (huniq (bd.U, bd.V) bd.hBall).trans (huniq (A.reflect d, G.reflect d) hb_ag).symm
      have hUeq : bd.U = A.reflect d := congrArg Prod.fst hUVeq
      have hVeq : bd.V = G.reflect d := congrArg Prod.snd hUVeq
      have hp := reducedFraction_reflect_props AG
      have hd_eq : max bd.U.natDegree bd.V.natDegree = d := by
        rw [hUeq, hVeq]; exact hp.2.2.2.2.2.1
      have hGref : bd.V.reflect (max bd.U.natDegree bd.V.natDegree) = G := by
        rw [hd_eq, hVeq]; exact hp.2.2.2.2.2.2.2.2
      have hAref : bd.U.reflect (max bd.U.natDegree bd.V.natDegree) = A := by
        rw [hd_eq, hUeq]; exact hp.2.2.2.2.2.2.2.1
      let ell := n - (adjacentCutoff n + max bd.U.natDegree bd.V.natDegree)
      let k := adjacentCutoff n + max bd.U.natDegree bd.V.natDegree + 1
      have hkl : k + ell = n + 1 := by
        have : d ≤ adjacentCutoff n := hp.1
        dsimp [k, ell, adjacentCutoff] at *; omega
      have hVS_jet : (X : TernaryPoly) ^ (n + 1) ∣ bd.V * S - bd.U := by
        rw [hS_eq, hUeq, hVeq]; exact centerVec_jet_dvd n AG
      have hSC : (X : TernaryPoly) ^ (n + 1) ∣ S - bd.C :=
        reciprocal_ball_center_precision bd.V S bd.C bd.U (n + 1) bd.hBall.2.1 hVS_jet
          ((pow_dvd_pow (X : TernaryPoly) (Nat.le_succ (n + 1))).trans bd.hC)
      have hD_dvd : (X : TernaryPoly) ^ ell ∣ bd.D := by
        apply X_pow_dvd_iff.mpr
        intro r hr
        have hsub : S - bd.C = X ^ k * bd.D := by linear_combination bd.hSD
        have hc := X_pow_dvd_iff.mp hSC (r + k) (by omega)
        rw [hsub, coeff_X_pow_mul] at hc
        exact hc
      have hS_n1 : S.coeff (n + 1) = 0 := coeff_X_mul_adjacentPolynomial_ge _ le_rfl
      have hD_ell : bd.D.coeff ell = -bd.C.coeff (n + 1) := by
        have hc := congrArg (fun p : TernaryPoly => p.coeff (n + 1)) bd.hSD
        have hDterm : (X ^ k * bd.D).coeff (n + 1) = bd.D.coeff ell := by
          rw [show n + 1 = ell + k by omega, coeff_X_pow_mul]
        change S.coeff (n + 1) = (bd.C + X ^ k * bd.D).coeff (n + 1) at hc
        rw [hS_n1, coeff_add, hDterm] at hc
        exact eq_neg_of_add_eq_zero_right hc.symm
      have hC_n1 : bd.C.coeff (n + 1) = adjacentResPair A G (X ^ n) :=
        center_jet_coeff_eq_resPair_X_pow AG bd.C
          (fun hd0 => bd.hC0 (by rw [hd_eq]; exact hd0))
          (by simpa only [hUeq, hVeq] using bd.hC)
      have hG_monic : (bd.V.reflect (max bd.U.natDegree bd.V.natDegree)).Monic :=
        (reflect_center_denominator bd.V _ bd.hBall.2.1 (le_max_right _ _)).1
      letI := adjacentBoxFintype hG_monic ell
      have heval := ball_principal_coeff_raw hG_monic (bd.U.reflect (max bd.U.natDegree bd.V.natDegree)) bd.D ell
      unfold adjacentUpperDef
      dsimp only
      rw [heval, ite_eq_left hD_dvd, hGref, hAref, hS_n1, neg_zero, AddChar.map_zero_eq_one,
        one_mul, hD_ell, hC_n1]
      unfold adjacentShiftedPrincipal
      ring
    lower_centers_distinct := fun AG AH hsame => by
      rw [adjacentCenter_apply, adjacentCenter_apply,
        (adjacentCharacter n).symm_apply_apply, (adjacentCharacter n).symm_apply_apply] at hsame
      let S₁ := X * adjacentPolynomial (centerVec n AG)
      let S₂ := X * adjacentPolynomial (centerVec n AH)
      have hdiff : (X : TernaryPoly) ^ n ∣ S₁ - S₂ := sameLowDigits_X_pow_n_dvd hsame
      have hp1 := reducedFraction_reflect_props AG
      have hle1 : adjacentCutoff n + AG.val.2.natDegree + 1 ≤ n := by
        have : AG.val.2.natDegree ≤ adjacentCutoff n := hp1.1
        unfold adjacentCutoff at *; omega
      have hVS₂U₁ : (X : TernaryPoly) ^ n ∣
          AG.val.2.reflect AG.val.2.natDegree * S₂ - AG.val.1.reflect AG.val.2.natDegree := by
        have h1 := (pow_dvd_pow (X : TernaryPoly) (Nat.le_succ n)).trans (centerVec_jet_dvd n AG)
        have h2 := hdiff.mul_left (AG.val.2.reflect AG.val.2.natDegree)
        convert h1.sub h2 using 1
        ring
      have hb1_on_S₂ : BallCenter (adjacentCutoff n) S₂
          (AG.val.1.reflect AG.val.2.natDegree) (AG.val.2.reflect AG.val.2.natDegree) := by
        refine ⟨?_, hp1.2.1, hp1.2.2.1, hp1.2.2.2.2.2.2.1, ?_⟩
        · rw [hp1.2.2.2.2.2.1]; exact hp1.1
        · unfold inApproximationBall
          rw [hp1.2.2.2.2.2.1]
          exact (pow_dvd_pow (X : TernaryPoly) hle1).trans hVS₂U₁
      exact reducedFraction_eq_of_ballCenter_same hb1_on_S₂ (centerVec_ballCenter hn AH) (by simp [S₂])
    lower_fiber_card := fun AG => by
      let s := (adjacentCharacter n).symm (adjacentCenter hn AG)
      have hcard :
          ((Finset.univ : Finset (AdjacentVectors n)).filter (fun x => adjacentSameLowDigits x s)).card =
            (Finset.univ : Finset (ZMod 3)).card := by
        symm
        refine Finset.card_bij
          (fun (c : ZMod 3) _ => fun i : Fin n => if i.val = n - 1 then c else s i) ?_ ?_ ?_
        · intro c _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
          dsimp only
          rw [ite_eq_right (Nat.ne_of_lt hi)]
        · intro c₁ _ c₂ _ h
          have hc := congrFun h ⟨n - 1, by omega⟩
          simpa using hc
        · intro x hx
          have hlow : adjacentSameLowDigits x s := (Finset.mem_filter.mp hx).2
          refine ⟨x ⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          funext i
          by_cases hi : i.val = n - 1
          · rw [ite_eq_left hi]
            congr 1
            exact Fin.ext hi.symm
          · rw [ite_eq_right hi]
            exact (hlow i (by have := i.isLt; omega)).symm
      rw [hcard, Finset.card_univ, ZMod.card]
    lower_on_fiber := fun AG x hsame => by
      rw [adjacentCenter_apply, (adjacentCharacter n).symm_apply_apply] at hsame
      let A := AG.val.1
      let G := AG.val.2
      let d := G.natDegree
      let χ := adjacentCharacter n x
      let bd := mkFreqBallData hn χ
      let S := X * adjacentPolynomial ((adjacentCharacter n).symm χ)
      let S₀ := X * adjacentPolynomial (centerVec n AG)
      have hsymm : (adjacentCharacter n).symm χ = x := (adjacentCharacter n).symm_apply_apply x
      have hS_eq : S = X * adjacentPolynomial x := by dsimp [S]; rw [hsymm]
      have hS0 : S.coeff 0 = 0 := by simp [S]
      have hdiff : (X : TernaryPoly) ^ n ∣ S - S₀ := by
        rw [hS_eq]; exact sameLowDigits_X_pow_n_dvd hsame
      have hp := reducedFraction_reflect_props AG
      have hVS_n : (X : TernaryPoly) ^ n ∣ G.reflect d * S - A.reflect d := by
        have h1 := (pow_dvd_pow (X : TernaryPoly) (Nat.le_succ n)).trans (centerVec_jet_dvd n AG)
        have h2 := hdiff.mul_left (G.reflect d)
        convert h1.add h2 using 1
        ring
      have hle_n : adjacentCutoff n + d + 1 ≤ n := by
        have : d ≤ adjacentCutoff n := hp.1
        unfold adjacentCutoff at *; omega
      have hb_ag : BallCenter (adjacentCutoff n) S (A.reflect d) (G.reflect d) := by
        refine ⟨?_, hp.2.1, hp.2.2.1, hp.2.2.2.2.2.2.1, ?_⟩
        · rw [hp.2.2.2.2.2.1]; exact hp.1
        · unfold inApproximationBall
          rw [hp.2.2.2.2.2.1]
          exact (pow_dvd_pow (X : TernaryPoly) hle_n).trans hVS_n
      obtain ⟨c, _, huniq⟩ := ball_partition (adjacentCutoff n) S hS0
      have hUVeq : (bd.U, bd.V) = (A.reflect d, G.reflect d) :=
        (huniq (bd.U, bd.V) bd.hBall).trans (huniq (A.reflect d, G.reflect d) hb_ag).symm
      have hUeq : bd.U = A.reflect d := congrArg Prod.fst hUVeq
      have hVeq : bd.V = G.reflect d := congrArg Prod.snd hUVeq
      have hd_eq : max bd.U.natDegree bd.V.natDegree = d := by
        rw [hUeq, hVeq]; exact hp.2.2.2.2.2.1
      have hGref : bd.V.reflect (max bd.U.natDegree bd.V.natDegree) = G := by
        rw [hd_eq, hVeq]; exact hp.2.2.2.2.2.2.2.2
      have hAref : bd.U.reflect (max bd.U.natDegree bd.V.natDegree) = A := by
        rw [hd_eq, hUeq]; exact hp.2.2.2.2.2.2.2.1
      let ell_m := (n - 1) - (adjacentCutoff n + max bd.U.natDegree bd.V.natDegree)
      let k := adjacentCutoff n + max bd.U.natDegree bd.V.natDegree + 1
      have hkl_m : k + ell_m = n := by
        have : d ≤ adjacentCutoff n := hp.1
        dsimp [k, ell_m, adjacentCutoff] at *; omega
      have hSC_n : (X : TernaryPoly) ^ n ∣ S - bd.C :=
        reciprocal_ball_center_precision bd.V S bd.C bd.U n bd.hBall.2.1
          (by rw [hUeq, hVeq]; exact hVS_n)
          ((pow_dvd_pow (X : TernaryPoly) (show n ≤ n + 2 by omega)).trans bd.hC)
      have hD_dvd_m : (X : TernaryPoly) ^ ell_m ∣ bd.D := by
        apply X_pow_dvd_iff.mpr
        intro r hr
        have hsub : S - bd.C = X ^ k * bd.D := by linear_combination bd.hSD
        have hc := X_pow_dvd_iff.mp hSC_n (r + k) (by omega)
        rw [hsub, coeff_X_pow_mul] at hc
        exact hc
      have hcancel : -(S.coeff n) + bd.D.coeff ell_m = -(bd.C.coeff n) := by
        have hc := congrArg (fun p : TernaryPoly => p.coeff n) bd.hSD
        have hDterm : (X ^ k * bd.D).coeff n = bd.D.coeff ell_m := by
          have h0 : (X ^ k * bd.D).coeff (ell_m + k) = bd.D.coeff ell_m := coeff_X_pow_mul bd.D k ell_m
          rwa [Nat.add_comm, hkl_m] at h0
        change S.coeff n = (bd.C + X ^ k * bd.D).coeff n at hc
        rw [coeff_add, hDterm] at hc
        linear_combination -hc
      have hCn : bd.C.coeff n = adjacentResPair A G (X ^ (n - 1)) := by
        have hC_m : (X : TernaryPoly) ^ ((n - 1) + 2) ∣ G.reflect d * bd.C - A.reflect d := by
          have := (pow_dvd_pow (X : TernaryPoly) (show (n - 1) + 2 ≤ n + 2 by omega)).trans bd.hC
          simpa only [hUeq, hVeq] using this
        have hres := center_jet_coeff_eq_resPair_X_pow (m := n - 1) AG bd.C
          (fun hd0 => bd.hC0 (by rw [hd_eq]; exact hd0)) hC_m
        simpa only [show (n - 1) + 1 = n by omega] using hres
      have hG_monic : (bd.V.reflect (max bd.U.natDegree bd.V.natDegree)).Monic :=
        (reflect_center_denominator bd.V _ bd.hBall.2.1 (le_max_right _ _)).1
      letI := adjacentBoxFintype hG_monic ell_m
      have heval := ball_principal_coeff_raw hG_monic (bd.U.reflect (max bd.U.natDegree bd.V.natDegree)) bd.D ell_m
      unfold adjacentLowerDef
      dsimp only
      rw [heval, ite_eq_left hD_dvd_m, hGref, hAref]
      have hpsi_comb : adjacentPsi (-(S.coeff n)) * adjacentPsi (bd.D.coeff ell_m) =
          adjacentPsi (-(adjacentResPair A G (X ^ (n - 1)))) := by
        rw [← AddChar.map_add_eq_mul, hcancel, hCn]
      unfold adjacentShiftedPrincipal
      calc
        adjacentPsi (-(S.coeff n)) *
          ((∑ H ∈ adjacentNumerators G, adjacentPsi (adjacentResPair A G H)) / (adjacentTotient G : ℂ) *
            adjacentPsi (bd.D.coeff ell_m) * (3 : ℂ) ^ (n - 1))
          = (3 : ℂ) ^ (n - 1) *
              ((∑ H ∈ adjacentNumerators G, adjacentPsi (adjacentResPair A G H)) / (adjacentTotient G : ℂ)) *
              (adjacentPsi (-(S.coeff n)) * adjacentPsi (bd.D.coeff ell_m)) := by ring
        _ = _ := by rw [hpsi_comb]
    lower_off_fibers := fun x hnot => by
      by_contra hne
      let χ := adjacentCharacter n x
      let S := X * adjacentPolynomial ((adjacentCharacter n).symm χ)
      have hsymm : (adjacentCharacter n).symm χ = x := (adjacentCharacter n).symm_apply_apply x
      have hS_eq : S = X * adjacentPolynomial x := by dsimp [S]; rw [hsymm]
      let bd := mkFreqBallData hn χ
      let d := max bd.U.natDegree bd.V.natDegree
      let k := B + d + 1
      let ell_m := (n - 1) - (B + d)
      have hkl_m : k + ell_m = n := by
        have hdB : d ≤ B := bd.hBall.1
        dsimp [B, k, ell_m, adjacentCutoff] at *; omega
      have hG : (bd.V.reflect d).Monic :=
        (reflect_center_denominator bd.V d bd.hBall.2.1 (le_max_right _ _)).1
      letI := adjacentBoxFintype hG ell_m
      have heval := ball_principal_coeff_raw hG (bd.U.reflect d) bd.D ell_m
      have hD_dvd : (X : TernaryPoly) ^ ell_m ∣ bd.D := by
        by_contra hnd
        rw [ite_eq_right hnd] at heval
        apply hne
        change adjacentPsi (-(S.coeff n)) *
          (phaseCoefficient (ballBoxPhase hG (bd.U.reflect d) bd.D ell_m adjacentPsi) 1 *
            (3 : ℂ) ^ (n - 1)) = 0
        rw [heval, zero_mul, mul_zero]
      have hSC : (X : TernaryPoly) ^ n ∣ S - bd.C := by
        have hsub : S - bd.C = X ^ k * bd.D := by linear_combination bd.hSD
        rw [hsub]
        have h1 : (X : TernaryPoly) ^ (k + ell_m) ∣ X ^ k * bd.D := by
          rw [pow_add]
          exact mul_dvd_mul_left (X ^ k) hD_dvd
        simpa only [hkl_m] using h1
      have hVSU : (X : TernaryPoly) ^ n ∣ bd.V * S - bd.U := by
        have h1 := hSC.mul_left bd.V
        have h2 := (pow_dvd_pow (X : TernaryPoly) (show n ≤ n + 2 by omega)).trans bd.hC
        convert h1.add h2 using 1
        ring
      have hrf := ballCenter_to_reducedFraction bd.hBall
      let AG : AdjacentReducedFraction (adjacentCutoff n) :=
        ⟨(bd.U.reflect d, bd.V.reflect d), hrf.1, hrf.2.1, hrf.2.2⟩
      have hAG_deg : AG.val.2.natDegree = d :=
        (reflect_center_denominator bd.V d bd.hBall.2.1 (le_max_right _ _)).2
      have hAG_Uref : AG.val.1.reflect AG.val.2.natDegree = bd.U := by
        rw [hAG_deg]; exact reflect_reflect
      have hAG_Vref : AG.val.2.reflect AG.val.2.natDegree = bd.V := by
        rw [hAG_deg]; exact reflect_reflect
      let S₀ := X * adjacentPolynomial (centerVec n AG)
      have hVS₀U : (X : TernaryPoly) ^ n ∣ bd.V * S₀ - bd.U := by
        have hj := (pow_dvd_pow (X : TernaryPoly) (Nat.le_succ n)).trans (centerVec_jet_dvd n AG)
        change (X : TernaryPoly) ^ n ∣ AG.val.2.reflect AG.val.2.natDegree * S₀ - AG.val.1.reflect AG.val.2.natDegree at hj
        rwa [hAG_Uref, hAG_Vref] at hj
      have hSS₀ : (X : TernaryPoly) ^ n ∣ S - S₀ :=
        reciprocal_ball_center_precision bd.V S S₀ bd.U n bd.hBall.2.1 hVSU hVS₀U
      apply hnot
      refine ⟨AG, ?_⟩
      rw [adjacentCenter_apply, (adjacentCharacter n).symm_apply_apply]
      intro i hi
      have hc := X_pow_dvd_iff.mp hSS₀ (i.val + 1) (by omega)
      rw [coeff_sub, sub_eq_zero, hS_eq] at hc
      dsimp only [S₀, adjacentPolynomial] at hc
      rw [coeff_X_mul, coeff_X_mul,
        Polynomial.ofFn_coeff_eq_val_of_lt x i.isLt,
        Polynomial.ofFn_coeff_eq_val_of_lt (centerVec n AG) i.isLt] at hc
      exact hc
    upper_center_norm_sq := fun AG => by
      let A := AG.val.1
      let G := AG.val.2
      let d := G.natDegree
      let χ := adjacentCenter hn AG
      let bd := mkFreqBallData hn χ
      let S := X * adjacentPolynomial ((adjacentCharacter n).symm χ)
      have hsymm : (adjacentCharacter n).symm χ = centerVec n AG := (adjacentCharacter n).symm_apply_apply _
      have hS_eq : S = X * adjacentPolynomial (centerVec n AG) := by dsimp [S]; rw [hsymm]
      have hS0 : S.coeff 0 = 0 := by simp [S]
      have hb_ag : BallCenter (adjacentCutoff n) S (A.reflect d) (G.reflect d) := by
        rw [hS_eq]; exact centerVec_ballCenter hn AG
      obtain ⟨c, _, huniq⟩ := ball_partition (adjacentCutoff n) S hS0
      have hUVeq : (bd.U, bd.V) = (A.reflect d, G.reflect d) :=
        (huniq (bd.U, bd.V) bd.hBall).trans (huniq (A.reflect d, G.reflect d) hb_ag).symm
      have hUeq : bd.U = A.reflect d := congrArg Prod.fst hUVeq
      have hVeq : bd.V = G.reflect d := congrArg Prod.snd hUVeq
      have hp := reducedFraction_reflect_props AG
      have hd_eq : max bd.U.natDegree bd.V.natDegree = d := by
        rw [hUeq, hVeq]; exact hp.2.2.2.2.2.1
      have hGref : bd.V.reflect (max bd.U.natDegree bd.V.natDegree) = G := by
        rw [hd_eq, hVeq]; exact hp.2.2.2.2.2.2.2.2
      have hAref : bd.U.reflect (max bd.U.natDegree bd.V.natDegree) = A := by
        rw [hd_eq, hUeq]; exact hp.2.2.2.2.2.2.2.1
      let ell := n - (adjacentCutoff n + max bd.U.natDegree bd.V.natDegree)
      let k := adjacentCutoff n + max bd.U.natDegree bd.V.natDegree + 1
      have hkl : k + ell = n + 1 := by
        have : d ≤ adjacentCutoff n := hp.1
        dsimp [k, ell, adjacentCutoff] at *; omega
      have hVS_jet : (X : TernaryPoly) ^ (n + 1) ∣ bd.V * S - bd.U := by
        rw [hS_eq, hUeq, hVeq]; exact centerVec_jet_dvd n AG
      have hSC : (X : TernaryPoly) ^ (n + 1) ∣ S - bd.C :=
        reciprocal_ball_center_precision bd.V S bd.C bd.U (n + 1) bd.hBall.2.1 hVS_jet
          ((pow_dvd_pow (X : TernaryPoly) (Nat.le_succ (n + 1))).trans bd.hC)
      have hD_dvd : (X : TernaryPoly) ^ ell ∣ bd.D := by
        apply X_pow_dvd_iff.mpr
        intro r hr
        have hsub : S - bd.C = X ^ k * bd.D := by linear_combination bd.hSD
        have hc := X_pow_dvd_iff.mp hSC (r + k) (by omega)
        rw [hsub, coeff_X_pow_mul] at hc
        exact hc
      have hG_monic : (bd.V.reflect (max bd.U.natDegree bd.V.natDegree)).Monic :=
        (reflect_center_denominator bd.V _ bd.hBall.2.1 (le_max_right _ _)).1
      letI := adjacentBoxFintype hG_monic ell
      have heval := ball_principal_coeff_raw hG_monic (bd.U.reflect (max bd.U.natDegree bd.V.natDegree)) bd.D ell
      dsimp only
      unfold adjacentUpperDef
      dsimp only
      rw [heval, ite_eq_left hD_dvd, hGref, hAref,
        adjacent_numerator_resPair_sum_eval AG.property.1 (mem_adjacentNumerators_iff'.mp AG.property.2.2).2]
      by_cases hsq : Squarefree AG.val.2
      · simp only [ite_eq_left hsq]
        simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
          adjacentPsi_norm_eq_one, one_mul, mul_one, Complex.norm_natCast, Complex.norm_ofNat]
        ring
      · simp [hsq]
    center_product := fun AG F hF => by
      let A := AG.val.1
      let G := AG.val.2
      let d := G.natDegree
      let χ := adjacentCenter hn AG
      let bd := mkFreqBallData hn χ
      let S := X * adjacentPolynomial ((adjacentCharacter n).symm χ)
      have hsymm : (adjacentCharacter n).symm χ = centerVec n AG := (adjacentCharacter n).symm_apply_apply _
      have hS_eq : S = X * adjacentPolynomial (centerVec n AG) := by dsimp [S]; rw [hsymm]
      have hS0 : S.coeff 0 = 0 := by simp [S]
      have hb_ag : BallCenter (adjacentCutoff n) S (A.reflect d) (G.reflect d) := by
        rw [hS_eq]; exact centerVec_ballCenter hn AG
      obtain ⟨c, _, huniq⟩ := ball_partition (adjacentCutoff n) S hS0
      have hUVeq : (bd.U, bd.V) = (A.reflect d, G.reflect d) :=
        (huniq (bd.U, bd.V) bd.hBall).trans (huniq (A.reflect d, G.reflect d) hb_ag).symm
      have hUeq : bd.U = A.reflect d := congrArg Prod.fst hUVeq
      have hVeq : bd.V = G.reflect d := congrArg Prod.snd hUVeq
      have hp := reducedFraction_reflect_props AG
      have hd_eq : max bd.U.natDegree bd.V.natDegree = d := by
        rw [hUeq, hVeq]; exact hp.2.2.2.2.2.1
      have hGref : bd.V.reflect (max bd.U.natDegree bd.V.natDegree) = G := by
        rw [hd_eq, hVeq]; exact hp.2.2.2.2.2.2.2.2
      have hAref : bd.U.reflect (max bd.U.natDegree bd.V.natDegree) = A := by
        rw [hd_eq, hUeq]; exact hp.2.2.2.2.2.2.2.1
      let ell_n := n - (adjacentCutoff n + max bd.U.natDegree bd.V.natDegree)
      let ell_m := (n - 1) - (adjacentCutoff n + max bd.U.natDegree bd.V.natDegree)
      let k := adjacentCutoff n + max bd.U.natDegree bd.V.natDegree + 1
      have hd_le_B : d ≤ adjacentCutoff n := hp.1
      have hkl_n : k + ell_n = n + 1 := by dsimp [k, ell_n, adjacentCutoff] at *; omega
      have hkl_m : k + ell_m = n := by dsimp [k, ell_m, adjacentCutoff] at *; omega
      have hell_lt : ell_m < ell_n := by dsimp [ell_m, ell_n, adjacentCutoff] at *; omega
      have hVS_jet : (X : TernaryPoly) ^ (n + 1) ∣ bd.V * S - bd.U := by
        rw [hS_eq, hUeq, hVeq]; exact centerVec_jet_dvd n AG
      have hSC : (X : TernaryPoly) ^ (n + 1) ∣ S - bd.C :=
        reciprocal_ball_center_precision bd.V S bd.C bd.U (n + 1) bd.hBall.2.1 hVS_jet
          ((pow_dvd_pow (X : TernaryPoly) (Nat.le_succ (n + 1))).trans bd.hC)
      have hD_dvd_n : (X : TernaryPoly) ^ ell_n ∣ bd.D := by
        apply X_pow_dvd_iff.mpr
        intro r hr
        have hsub : S - bd.C = X ^ k * bd.D := by linear_combination bd.hSD
        have hc := X_pow_dvd_iff.mp hSC (r + k) (by omega)
        rw [hsub, coeff_X_pow_mul] at hc
        exact hc
      have hD_dvd_m : (X : TernaryPoly) ^ ell_m ∣ bd.D :=
        (pow_dvd_pow (X : TernaryPoly) (le_of_lt hell_lt)).trans hD_dvd_n
      have hD_ell_m : bd.D.coeff ell_m = 0 := X_pow_dvd_iff.mp hD_dvd_n ell_m hell_lt
      have hS_n1 : S.coeff (n + 1) = 0 := coeff_X_mul_adjacentPolynomial_ge _ le_rfl
      have hD_ell_n : bd.D.coeff ell_n = -bd.C.coeff (n + 1) := by
        have hc := congrArg (fun p : TernaryPoly => p.coeff (n + 1)) bd.hSD
        have hDterm : (X ^ k * bd.D).coeff (n + 1) = bd.D.coeff ell_n := by
          rw [show n + 1 = ell_n + k by omega, coeff_X_pow_mul]
        change S.coeff (n + 1) = (bd.C + X ^ k * bd.D).coeff (n + 1) at hc
        rw [hS_n1, coeff_add, hDterm] at hc
        exact eq_neg_of_add_eq_zero_right hc.symm
      have hS_n : S.coeff n = bd.C.coeff n := by
        have hc := congrArg (fun p : TernaryPoly => p.coeff n) bd.hSD
        have hDterm : (X ^ k * bd.D).coeff n = bd.D.coeff ell_m := by
          have hcoef := coeff_X_pow_mul bd.D k ell_m
          rwa [Nat.add_comm, hkl_m] at hcoef
        change S.coeff n = (bd.C + X ^ k * bd.D).coeff n at hc
        rw [coeff_add, hDterm, hD_ell_m, add_zero] at hc
        exact hc
      have hG_monic : (bd.V.reflect (max bd.U.natDegree bd.V.natDegree)).Monic :=
        (reflect_center_denominator bd.V _ bd.hBall.2.1 (le_max_right _ _)).1
      have heval_n := @ball_principal_coeff_raw _ hG_monic
        (bd.U.reflect (max bd.U.natDegree bd.V.natDegree)) bd.D ell_n (adjacentBoxFintype hG_monic ell_n)
      have heval_m := @ball_principal_coeff_raw _ hG_monic
        (bd.U.reflect (max bd.U.natDegree bd.V.natDegree)) bd.D ell_m (adjacentBoxFintype hG_monic ell_m)
      dsimp only
      unfold adjacentUpperDef adjacentLowerDef
      dsimp only
      rw [heval_n, heval_m, ite_eq_left hD_dvd_n, ite_eq_left hD_dvd_m, hGref, hAref,
        adjacent_numerator_resPair_sum_eval AG.property.1 (mem_adjacentNumerators_iff'.mp AG.property.2.2).2]
      by_cases hsq : Squarefree AG.val.2
      · simp only [ite_eq_left hsq]
        have hsign_sq :
            ((-1 : ℂ) ^ (normalizedFactors G).toFinset.card) *
              ((-1 : ℂ) ^ (normalizedFactors G).toFinset.card) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        have hchi_neg : χ (-adjacentTarget n F) =
            adjacentPsi (-(∑ j : Fin n, bd.C.coeff (j.val + 1) * adjacentTarget n F j)) := by
          change adjacentCharacter n (centerVec n AG) (-adjacentTarget n F) = _
          rw [adjacentCharacter_apply]
          congr 1
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hCj : bd.C.coeff (j.val + 1) = centerVec n AG j := by
            have hc := X_pow_dvd_iff.mp hSC (j.val + 1) (by omega)
            rw [coeff_sub, sub_eq_zero] at hc
            have hSj : S.coeff (j.val + 1) = centerVec n AG j := by
              rw [hS_eq, coeff_X_mul, adjacentPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt]
            exact hc.symm.trans hSj
          simp only [Pi.neg_apply, hCj, mul_neg]
        have hphase_eq :
            bd.C.coeff (n + 1) + bd.C.coeff n +
              ∑ j : Fin n, bd.C.coeff (j.val + 1) * adjacentTarget n F j =
              adjacentResPair A G F := by
          by_cases hd0 : d = 0
          · have hCzero : bd.C = 0 := bd.hC0 (by rw [hd_eq]; exact hd0)
            have hAzero : A = 0 := by
              have hdeg : A.natDegree ≤ 0 := by
                have h1 : A.natDegree ≤ d := mem_adjacentNumerators_natDegree_le AG.property.2.2
                omega
              have hA0 : A.coeff 0 = 0 :=
                (mem_adjacentNumerators_iff'.mp AG.property.2.2).1 0 (by change d ≤ 0; omega)
              rw [eq_C_of_natDegree_le_zero hdeg, hA0, map_zero]
            rw [hCzero, hAzero]
            simp [adjacentResPair]
          · rw [← centered_phase_sum_eq_mul_reverse (by omega) bd.C F hF]
            obtain ⟨hFm, hFd⟩ := mem_monics_iff.mp hF
            have hGmon : G.Monic := AG.property.1
            have hAdeg : A.natDegree ≤ d := mem_adjacentNumerators_natDegree_le AG.property.2.2
            have hQdeg : ((A * F) /ₘ G).natDegree ≤ n := by
              rw [natDegree_divByMonic _ hGmon]
              have hm := natDegree_mul_le (p := A) (q := F)
              dsimp [d] at *; omega
            have hRlt : ((A * F) %ₘ G).degree < (d : WithBot ℕ) := by
              simpa only [degree_eq_natDegree hGmon.ne_zero] using degree_modByMonic_lt (A * F) hGmon
            have hdiv : A * F = ((A * F) /ₘ G) * G + (A * F) %ₘ G := by
              simpa only [add_comm, mul_comm] using (modByMonic_add_div (A * F) G).symm
            have hCjet : (X : TernaryPoly) ^ (n + 2) ∣ G.reflect d * bd.C - A.reflect d := by
              simpa only [hUeq, hVeq] using bd.hC
            exact reciprocal_center_jet_phase A G F ((A * F) /ₘ G) ((A * F) %ₘ G) bd.C d n
              (Nat.pos_of_ne_zero hd0) hAdeg le_rfl hFd hQdeg hp.2.1 hRlt hdiv hCjet
        rw [hS_n1, neg_zero, AddChar.map_zero_eq_one, one_mul, hD_ell_n, hD_ell_m,
          AddChar.map_zero_eq_one, mul_one, hS_n, hchi_neg]
        have hpsi_comb :
            adjacentPsi (-bd.C.coeff (n + 1)) * adjacentPsi (-bd.C.coeff n) *
              adjacentPsi (-(∑ j : Fin n, bd.C.coeff (j.val + 1) * adjacentTarget n F j)) =
              adjacentFractionPhase adjacentPsi A G F := by
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          unfold adjacentFractionPhase
          congr 1
          rw [← hphase_eq]
          ring
        calc
          ((-1 : ℂ) ^ (normalizedFactors G).toFinset.card / (adjacentTotient G : ℂ) *
              adjacentPsi (-bd.C.coeff (n + 1)) * (3 : ℂ) ^ n) *
            (adjacentPsi (-bd.C.coeff n) *
              ((-1 : ℂ) ^ (normalizedFactors G).toFinset.card / (adjacentTotient G : ℂ) * (3 : ℂ) ^ (n - 1))) *
            adjacentPsi (-(∑ j : Fin n, bd.C.coeff (j.val + 1) * adjacentTarget n F j))
            = (((-1 : ℂ) ^ (normalizedFactors G).toFinset.card *
                (-1 : ℂ) ^ (normalizedFactors G).toFinset.card) *
                ((3 : ℂ) ^ n * (3 : ℂ) ^ (n - 1)) / (adjacentTotient G : ℂ) ^ 2) *
              (adjacentPsi (-bd.C.coeff (n + 1)) * adjacentPsi (-bd.C.coeff n) *
                adjacentPsi (-(∑ j : Fin n, bd.C.coeff (j.val + 1) * adjacentTarget n F j))) := by ring
          _ = (3 : ℂ) ^ n * (3 : ℂ) ^ (n - 1) / (adjacentTotient G : ℂ) ^ 2 *
              adjacentFractionPhase adjacentPsi A G F := by rw [hsign_sq, one_mul, hpsi_comb]
      · simp only [ite_eq_right hsq, zero_div, zero_mul, mul_zero]
  }⟩

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.top_residual_sum_eq
#print axioms AdjacentDegreeExceptionalSet.Exceptional.ball_principal_coeff_raw
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_numerator_resPair_sum_eval
#print axioms AdjacentDegreeExceptionalSet.Exceptional.centered_phase_sum_eq_mul_reverse
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_step1_principal_support
