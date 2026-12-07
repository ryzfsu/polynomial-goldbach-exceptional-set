/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.AdjacentSpectrumDef
public import AdjacentDegreeExceptionalSet.AdjacentRamanujanCRT

/-!
# The principal term in Fourier inversion

Proves:
1. `adjacent_step2_complex_inverse_eq`: exact complex inverse-Fourier identity matching
   `(∑ χ, s.upper χ * s.lower χ * χ (-adjacentTarget n F)) / 3^n` with
   `3^(n-1) * adjacentTruncatedSeries (adjacentCutoff n) F`, including exact normalization and the
   modulus-one (`0 / 1`) contribution, via the CRT Ramanujan product (`AdjacentRamanujanCRT`).
2. `adjacent_step2_main_fourier`: corollary for Step 3 showing
   `classFourier (adjacentInverseMain n s.upper s.lower) χ = s.upper χ * s.lower χ` for all `χ`.
3. `adjacent_step2_truncated_series_lower`: explicit tilted-Euler bound `≤ exp(26 + n / 12)` and
   `SingularTail.finiteDegreeTail` / `truncatedSeriesLower` giving `1 / 8 ≤ adjacentTruncatedSeries B F`
   for `180 ≤ n` and `F ∈ monics (ZMod 3) n`.
4. `adjacent_step2_inverse_series`: exact target signature of `AdjacentMainVariance.adjacent_step2_inverse_series`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial UniqueFactorizationMonoid
open AdjacentDegreeExceptionalSet AdjacentDegreeExceptionalSet.ArithmeticEuler
open AdjacentDegreeExceptionalSet.Ternary AdjacentDegreeExceptionalSet.HayesCharacterEstimates

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section
open Classical

set_option maxHeartbeats 1200000

/-! ### 1. Reduced numerators ↔ residue units (including `G = 1`) -/

theorem mem_adjacentNumerators_iff {G A : TernaryPoly} :
    A ∈ adjacentNumerators G ↔ (∀ k, G.natDegree ≤ k → A.coeff k = 0) ∧ IsCoprime A G := by
  unfold adjacentNumerators
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, _, rfl⟩, hcop⟩
    refine ⟨fun k hk => ?_, hcop⟩
    exact Polynomial.ofFn_coeff_eq_zero_of_ge x hk
  · rintro ⟨hdeg, hcop⟩
    refine ⟨⟨fun i => A.coeff i.val, Finset.mem_univ _, ?_⟩, hcop⟩
    ext k
    by_cases hk : k < G.natDegree
    · exact Polynomial.ofFn_coeff_eq_val_of_lt _ hk
    · exact (Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_lt hk)).trans
        (hdeg k (Nat.le_of_not_lt hk)).symm

private theorem modByMonic_coeff_eq_zero_of_ge {G A : TernaryPoly} (hG : G.Monic)
    {k : ℕ} (hk : G.natDegree ≤ k) : (A %ₘ G).coeff k = 0 := by
  apply coeff_eq_zero_of_degree_lt
  refine (degree_modByMonic_lt A hG).trans_le ?_
  rw [degree_eq_natDegree hG.ne_zero]
  exact_mod_cast hk

private theorem isUnit_mk_iff_isCoprime {G A : TernaryPoly} :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) A) ↔ IsCoprime A G := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨B, hB⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (Residue (ZMod 3) G)ˣ) : Residue (ZMod 3) G)
    have hmul : Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) (B * A - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hB, ← hu]
      simpa using u.inv_val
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

theorem sum_adjacentNumerators_eq_sum_units {G : TernaryPoly} (hG : G.Monic)
    [Fintype (Residue (ZMod 3) G)ˣ]
    (g : TernaryPoly → ℂ) (f : (Residue (ZMod 3) G)ˣ → ℂ)
    (hg : ∀ A ∈ adjacentNumerators G, ∀ u : (Residue (ZMod 3) G)ˣ,
      u.val = Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) A → g A = f u) :
    (∑ A ∈ adjacentNumerators G, g A) = ∑ u : (Residue (ZMod 3) G)ˣ, f u := by
  refine Finset.sum_bij
    (fun A hA => (isUnit_mk_iff_isCoprime.mpr (mem_adjacentNumerators_iff.mp hA).2).unit)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro A₁ hA₁ A₂ hA₂ heq
    have hmk : Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) A₁ =
        Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) A₂ := by
      have h1 := congrArg Units.val heq
      simpa only [IsUnit.unit_spec] using h1
    have hdvd : G ∣ A₁ - A₂ := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, hmk, sub_self]
    by_contra hne
    have hsub : A₁ - A₂ ≠ 0 := sub_ne_zero.mpr hne
    have hle : G.natDegree ≤ (A₁ - A₂).natDegree := natDegree_le_of_dvd hdvd hsub
    have hzero : (A₁ - A₂).coeff (A₁ - A₂).natDegree = 0 := by
      rw [coeff_sub, (mem_adjacentNumerators_iff.mp hA₁).1 _ hle,
        (mem_adjacentNumerators_iff.mp hA₂).1 _ hle, sub_self]
    exact leadingCoeff_ne_zero.mpr hsub (by simpa [coeff_natDegree] using hzero)
  · intro u _
    obtain ⟨B, hB⟩ := Ideal.Quotient.mk_surjective u.val
    let A := B %ₘ G
    have hmkA : Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) A = u.val := by
      rw [← hB, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (dvd_modByMonic_sub B G))
    have hcopA : IsCoprime A G := isUnit_mk_iff_isCoprime.mp (hmkA.symm ▸ u.isUnit)
    have hmemA : A ∈ adjacentNumerators G :=
      mem_adjacentNumerators_iff.mpr ⟨fun k hk => modByMonic_coeff_eq_zero_of_ge hG hk, hcopA⟩
    refine ⟨A, hmemA, Units.ext ?_⟩
    simpa only [IsUnit.unit_spec] using hmkA
  · intro A hA
    exact hg A hA _ (IsUnit.unit_spec _)

theorem adjacentFractionPhase_eq_residueCoeff {G : TernaryPoly} (hG : G.Monic)
    (psi : AddChar (ZMod 3) ℂ) (A F : TernaryPoly) :
    adjacentFractionPhase psi A G F =
      psi (residueCoeff G (-F) hG
        (Ideal.Quotient.mk (Ideal.span ({G} : Set TernaryPoly)) A)) := by
  unfold adjacentFractionPhase adjacentResPair
  change psi (-(((A * F) %ₘ G).coeff (G.natDegree - 1))) =
    psi ((((-F) * A) %ₘ G).coeff (G.natDegree - 1))
  have hneg : ((-F) * A) %ₘ G = -((A * F) %ₘ G) := by
    rw [show (-F) * A = -(A * F) by ring]
    exact map_neg (modByMonicHom G) (A * F)
  rw [hneg, coeff_neg]

theorem adjacent_numerators_ramanujan_sum (T : Finset TernaryPoly)
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P)
    (F : TernaryPoly) (psi : AddChar (ZMod 3) ℂ) (hpsi : psi ≠ 1) :
    (∑ A ∈ adjacentNumerators (∏ P ∈ T, P), adjacentFractionPhase psi A (∏ P ∈ T, P) F) =
      ∏ P ∈ T, if P ∣ F then ((3 : ℂ) ^ P.natDegree - 1) else -1 := by
  let G := ∏ P ∈ T, P
  have hG : G.Monic := monic_prod_of_monic _ _ fun P hP => (hT P hP).1
  letI : Fintype (Residue (ZMod 3) G) := HayesCharacterEstimates.residueFintype G hG.ne_zero
  letI : Fintype (Residue (ZMod 3) G)ˣ := Fintype.ofFinite _
  rw [sum_adjacentNumerators_eq_sum_units hG _ (fun u => psi (residueCoeff G (-F) hG u.val))
    (fun A _ u hu => by rw [hu, adjacentFractionPhase_eq_residueCoeff hG psi A F])]
  rw [adjacent_squarefree_ramanujan_sum T hT (-F) psi hpsi]
  apply Finset.prod_congr rfl
  intro P _
  simp only [dvd_neg]

/-! ### 2. Squarefree divisor bijection and exact complex inverse transform -/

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

private def lowPrimeSets (B : ℕ) : Finset (Finset TernaryPoly) :=
  (AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B).powerset.filter (fun T => (∑ P ∈ T, P.natDegree) ≤ B)

private theorem lowPrimeSets_mem_spec {B : ℕ} {T : Finset TernaryPoly}
    (hT : T ∈ lowPrimeSets B) :
    (∀ P ∈ T, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ B) ∧
      (∑ P ∈ T, P.natDegree) ≤ B := by
  obtain ⟨hpow, hdeg⟩ := Finset.mem_filter.mp hT
  exact ⟨fun P hP => (AdjacentDegreeExceptionalSet.EulerProduct.mem_primesThrough P B).mp (Finset.mem_powerset.mp hpow hP), hdeg⟩

private theorem primeIncrement_cast_eq {F P : TernaryPoly} (hPi : Irreducible P) :
    (if P ∣ F then ((3 : ℂ) ^ P.natDegree - 1) else -1) /
      (((3 ^ P.natDegree - 1 : ℕ) : ℂ) ^ 2) =
      ((AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F P : ℝ) : ℂ) := by
  have hpos : 1 ≤ P.natDegree := irreducible_natDegree_pos hPi
  have h3le : 1 ≤ 3 ^ P.natDegree := Nat.one_le_pow _ _ (by norm_num)
  have h3real : (3 : ℝ) ≤ (3 : ℝ) ^ P.natDegree := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hpos
  have hneR : (3 : ℝ) ^ P.natDegree - 1 ≠ 0 := by linarith
  have hneC : (3 : ℂ) ^ P.natDegree - 1 ≠ 0 := by
    intro h
    apply hneR
    exact Complex.ofReal_injective (by push_cast; exact h)
  have hcast : ((3 ^ P.natDegree - 1 : ℕ) : ℂ) = (3 : ℂ) ^ P.natDegree - 1 := by
    rw [Nat.cast_sub h3le, Nat.cast_pow, Nat.cast_one]
    norm_num
  rw [hcast, AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement, AdjacentDegreeExceptionalSet.EulerProduct.primeLoss]
  split_ifs
  · push_cast
    field_simp [hneC]
  · push_cast
    field_simp [hneC]

/-- Exact complex inverse-Fourier identity (with normalization and `0 / 1` term included). -/
theorem adjacent_step2_complex_inverse_eq {n : ℕ} (hn : 180 ≤ n) (s : AdjacentPrincipalSpectrum n)
    (F : TernaryPoly) (hF : F ∈ monics (ZMod 3) n) :
    (∑ χ : AddChar (AdjacentVectors n) ℂ, s.upper χ * s.lower χ * χ (-adjacentTarget n F)) / (3 : ℂ) ^ n =
      (((3 : ℝ) ^ (n - 1) * adjacentTruncatedSeries (adjacentCutoff n) F : ℝ) : ℂ) := by
  let B := adjacentCutoff n
  letI : Fintype (AdjacentReducedFraction B) := Fintype.ofInjective s.center s.center.injective
  have h3n : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  -- Step A: Restrict the dual sum to the image of `s.center` using `s.upper_off_centers`.
  have hrestrict :
      (∑ χ : AddChar (AdjacentVectors n) ℂ, s.upper χ * s.lower χ * χ (-adjacentTarget n F)) =
        ∑ AG : AdjacentReducedFraction B,
          s.upper (s.center AG) * s.lower (s.center AG) * (s.center AG) (-adjacentTarget n F) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image s.center))]
    · rw [Finset.sum_image (fun a _ b _ h => s.center.injective h)]
    · intro χ _ hnot
      have hnot' : ¬ ∃ AG, s.center AG = χ := by
        rintro ⟨AG, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨AG, Finset.mem_univ _, rfl⟩)
      rw [s.upper_off_centers χ hnot', zero_mul, zero_mul]
  rw [hrestrict]
  -- Step B: Substitute `s.center_product` and regroup by squarefree monic denominator `G`.
  have hprod :
      (∑ AG : AdjacentReducedFraction B,
        s.upper (s.center AG) * s.lower (s.center AG) * (s.center AG) (-adjacentTarget n F)) =
        ∑ G ∈ sqfreeDenoms B,
          ∑ A ∈ adjacentNumerators G,
            (3 : ℂ) ^ n * (3 : ℂ) ^ (n - 1) / (adjacentTotient G : ℂ) ^ 2 *
              adjacentFractionPhase s.psi A G F := by
    have hsubst :
        (∑ AG : AdjacentReducedFraction B,
          s.upper (s.center AG) * s.lower (s.center AG) * (s.center AG) (-adjacentTarget n F)) =
          ∑ AG ∈ (Finset.univ : Finset (AdjacentReducedFraction B)).filter (fun AG => Squarefree AG.val.2),
            (3 : ℂ) ^ n * (3 : ℂ) ^ (n - 1) / (adjacentTotient AG.val.2 : ℂ) ^ 2 *
              adjacentFractionPhase s.psi AG.val.1 AG.val.2 F := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro AG _
      exact s.center_product AG F hF
    rw [hsubst]
    let term (GA : Σ _ : TernaryPoly, TernaryPoly) : ℂ :=
      (3 : ℂ)^n * (3 : ℂ)^(n-1) / (adjacentTotient GA.1 : ℂ)^2 *
        adjacentFractionPhase s.psi GA.2 GA.1 F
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
  rw [hprod]
  -- Step C: Reindex `sqfreeDenoms B` by degree-bounded subsets `T ∈ lowPrimeSets B`.
  have hbij :
      (∑ G ∈ sqfreeDenoms B,
        ∑ A ∈ adjacentNumerators G,
          (3 : ℂ) ^ n * (3 : ℂ) ^ (n - 1) / (adjacentTotient G : ℂ) ^ 2 *
            adjacentFractionPhase s.psi A G F) =
        ∑ T ∈ lowPrimeSets B,
          (3 : ℂ) ^ n * (3 : ℂ) ^ (n - 1) *
            ∏ P ∈ T, ((AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F P : ℝ) : ℂ) := by
    symm
    refine Finset.sum_bij (fun T _ => ∏ P ∈ T, P) ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTm, hTdeg⟩ := lowPrimeSets_mem_spec hT
      refine mem_sqfreeDenoms_iff.mpr ⟨monic_prod_of_monic _ _ fun P hP => (hTm P hP).1, ?_, ?_⟩
      · rw [natDegree_prod_monic T fun P hP => (hTm P hP).1]
        exact hTdeg
      · exact squarefree_prod_monic_irred T fun P hP => ⟨(hTm P hP).1, (hTm P hP).2.1⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := lowPrimeSets_mem_spec hT₁
      have h2 := lowPrimeSets_mem_spec hT₂
      rw [← normalizedFactors_toFinset_prod_monic_irred T₁ (fun P hP => ⟨(h1.1 P hP).1, (h1.1 P hP).2.1⟩),
        heq,
        normalizedFactors_toFinset_prod_monic_irred T₂ (fun P hP => ⟨(h2.1 P hP).1, (h2.1 P hP).2.1⟩)]
    · intro G hG
      obtain ⟨hGm, hGdeg, hGsq⟩ := mem_sqfreeDenoms_iff.mp hG
      let T := (normalizedFactors G).toFinset
      have hTprod : (∏ P ∈ T, P) = G := prod_normalizedFactors_toFinset_of_squarefree hGm hGsq
      have hTsub : T ⊆ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B := by
        intro P hP
        obtain ⟨hPi, hPm, hPdvd⟩ :=
          (Polynomial.mem_normalizedFactors_iff hGm.ne_zero).mp (Multiset.mem_toFinset.mp hP)
        exact (AdjacentDegreeExceptionalSet.EulerProduct.mem_primesThrough P B).mpr
          ⟨hPm, hPi, (natDegree_le_of_dvd hPdvd hGm.ne_zero).trans hGdeg⟩
      have hTdeg : (∑ P ∈ T, P.natDegree) ≤ B := by
        rw [← natDegree_prod_monic T (fun P hP =>
          ((Polynomial.mem_normalizedFactors_iff hGm.ne_zero).mp
            (Multiset.mem_toFinset.mp hP)).2.1), hTprod]
        exact hGdeg
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hTdeg⟩, hTprod⟩
    · intro T hT
      obtain ⟨hTm, _⟩ := lowPrimeSets_mem_spec hT
      have hT' : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP => ⟨(hTm P hP).1, (hTm P hP).2.1⟩
      rw [← Finset.mul_sum, adjacent_numerators_ramanujan_sum T hT' F s.psi s.psi_nontrivial]
      unfold adjacentTotient
      rw [adjacent_totient_prod_monic_irred T hT', Nat.cast_prod, ← Finset.prod_pow,
        div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro P hP
      exact (primeIncrement_cast_eq (hTm P hP).2.1).symm
  rw [hbij, ← Finset.mul_sum, mul_assoc, mul_div_cancel_left₀ _ h3n]
  unfold adjacentTruncatedSeries lowPrimeSets
  push_cast
  rfl

/-- Real-part inverse-Fourier identity (first clause of `adjacent_step2_inverse_series`). -/
theorem adjacent_step2_inverse_eq {n : ℕ} (hn : 180 ≤ n) (s : AdjacentPrincipalSpectrum n)
    (F : TernaryPoly) (hF : F ∈ monics (ZMod 3) n) :
    adjacentInverseMain n s.upper s.lower (adjacentTarget n F) =
      (3 : ℝ) ^ (n - 1) * adjacentTruncatedSeries (adjacentCutoff n) F := by
  unfold adjacentInverseMain
  rw [adjacent_step2_complex_inverse_eq hn s F hF, Complex.ofReal_re]

/-- Bonus for Step 3: `adjacentInverseMain` has exact Fourier transform `s.upper * s.lower`
because the complex inverse transform is purely real at every `x : AdjacentVectors n`. -/
theorem adjacent_step2_main_fourier {n : ℕ} (hn : 180 ≤ n) (s : AdjacentPrincipalSpectrum n)
    (χ : AddChar (AdjacentVectors n) ℂ) :
    classFourier (adjacentInverseMain n s.upper s.lower) χ = s.upper χ * s.lower χ := by
  have hreal : ∀ x : AdjacentVectors n,
      ((adjacentInverseMain n s.upper s.lower x : ℝ) : ℂ) =
        (∑ ψ : AddChar (AdjacentVectors n) ℂ, s.upper ψ * s.lower ψ * ψ (-x)) / (3 : ℂ) ^ n := by
    intro x
    let F : TernaryPoly := X ^ n + X ^ (n - 1) + adjacentPolynomial x
    have hdeg_x : (adjacentPolynomial x).natDegree < n :=
      Polynomial.ofFn_natDegree_lt (by omega) x
    have hdeg_tail : (X ^ (n - 1) + adjacentPolynomial x : TernaryPoly).natDegree < n := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_X_pow]
      exact max_lt (by omega) hdeg_x
    have hFdeg : F.natDegree = n := by
      rw [show F = X ^ n + (X ^ (n - 1) + adjacentPolynomial x) by dsimp [F]; ring,
        natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hdeg_tail),
        natDegree_X_pow]
    have hFmonic : F.Monic := by
      rw [Monic.def, leadingCoeff, hFdeg]
      rw [show F = X ^ n + (X ^ (n - 1) + adjacentPolynomial x) by dsimp [F]; ring,
        coeff_add, coeff_X_pow_self, coeff_eq_zero_of_natDegree_lt hdeg_tail, add_zero]
    have hFmem : F ∈ monics (ZMod 3) n := mem_monics_iff.mpr ⟨hFmonic, hFdeg⟩
    have htarget : adjacentTarget n F = x := by
      funext i
      unfold adjacentTarget
      have hsub : F - X ^ n - X ^ (n - 1) = adjacentPolynomial x := by dsimp [F]; ring
      rw [hsub]
      exact Polynomial.ofFn_coeff_eq_val_of_lt x i.isLt
    have hcx := adjacent_step2_complex_inverse_eq hn s F hFmem
    rw [htarget] at hcx
    unfold adjacentInverseMain
    rw [hcx, Complex.ofReal_re]
  have h3n : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold classFourier
  simp_rw [hreal, div_mul_eq_mul_div, ← Finset.sum_div]
  have hswap :
      (∑ x : AdjacentVectors n, (∑ ψ : AddChar (AdjacentVectors n) ℂ, s.upper ψ * s.lower ψ * ψ (-x)) * χ x) =
        ∑ ψ : AddChar (AdjacentVectors n) ℂ,
          (s.upper ψ * s.lower ψ) * ∑ x : AdjacentVectors n, ψ (-x) * χ x := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ψ _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hswap]
  have horth : ∀ ψ : AddChar (AdjacentVectors n) ℂ,
      (∑ x : AdjacentVectors n, ψ (-x) * χ x) = if ψ = χ then (3 : ℂ) ^ n else 0 := by
    intro ψ
    let t := s.character.symm ψ
    let r := s.character.symm χ
    have hψ : ψ = s.character t := (s.character.apply_symm_apply ψ).symm
    have hχ : χ = s.character r := (s.character.apply_symm_apply χ).symm
    have hterm : ∀ x : AdjacentVectors n, ψ (-x) * χ x = s.character (r - t) x := by
      intro x
      rw [hψ, hχ, s.character_apply, s.character_apply, s.character_apply,
        ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.neg_apply, Pi.sub_apply]
      ring
    simp_rw [hterm]
    by_cases hEq : ψ = χ
    · rw [ite_eq_left hEq]
      have hrt : r - t = 0 := sub_eq_zero.mpr (congrArg s.character.symm hEq.symm)
      have hone : ∀ x : AdjacentVectors n, s.character (r - t) x = 1 := by
        intro x
        rw [hrt, s.character_apply]
        simp
      simp_rw [hone]
      simp [AdjacentVectors, Fintype.card_fun, ZMod.card]
    · rw [ite_eq_right hEq]
      have hne1 : s.character (r - t) ≠ 1 := by
        intro h1
        have hzero : s.character 0 = 1 := by
          ext x
          rw [s.character_apply]
          simp
        have hrt0 : r - t = 0 := s.character.injective (h1.trans hzero.symm)
        have hrt : r = t := sub_eq_zero.mp hrt0
        exact hEq (by rw [hψ, hχ, hrt])
      exact AddChar.sum_eq_zero_of_ne_one hne1
  simp_rw [horth, mul_ite, mul_zero]
  rw [Finset.sum_eq_single χ (fun ψ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ χ) h),
    ite_eq_left rfl, mul_div_cancel_right₀ _ h3n]

/-! ### 3. Tilted Euler bound and finite-degree tail (`1 / 8 ≤ adjacentTruncatedSeries`) -/

private theorem primes_card_le_pow (d : ℕ) : (primes (ZMod 3) d).card ≤ 3 ^ d := by
  have h := Finset.card_filter_le (s := monics (ZMod 3) d) Irreducible
  simpa [primes, monics_card, ZMod.card] using h

private theorem three_mul_two_pow_le_three_pow_sub_one {d : ℕ} (hd : 4 ≤ d) :
    3 * (2 : ℝ) ^ d ≤ (3 : ℝ) ^ d - 1 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (2 : ℝ), pow_succ (3 : ℝ)]
    linarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity]

private theorem two_pow_div_sub_one_le_deg_div_twelve {d : ℕ} (hd : 4 ≤ d) :
    ((3 : ℝ) ^ d - 1)⁻¹ * (2 : ℝ) ^ d ≤ (d : ℝ) / 12 := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ d - 1 := by
    have h1 : (3 : ℝ) ^ 4 ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    linarith [show (81 : ℝ) = (3 : ℝ) ^ 4 by norm_num]
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hkey := three_mul_two_pow_le_three_pow_sub_one hd
  rw [inv_mul_eq_div, div_le_div_iff₀ h3pos (by norm_num : (0 : ℝ) < 12)]
  nlinarith

private theorem geometric_two_thirds (m : ℕ) :
    (∑ j ∈ Finset.range m, (2 : ℝ) / 3 ^ 0 * ((2 / 3 : ℝ) ^ j)) =
      6 * (1 - (2 / 3 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem sum_loss_tilted_le (B : ℕ) :
    (∑ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
      ((3 : ℝ) ^ P.natDegree - 1)⁻¹ ^ 2 * (2 : ℝ) ^ P.natDegree) ≤ 51 / 16 := by
  have hdis (i j : ℕ) (hij : i ≠ j) : Disjoint (primes (ZMod 3) i) (primes (ZMod 3) j) := by
    apply Finset.disjoint_left.mpr
    intro P hi hj
    exact hij ((mem_primes_iff.mp hi).2.1.symm.trans (mem_primes_iff.mp hj).2.1)
  unfold AdjacentDegreeExceptionalSet.EulerProduct.primesThrough
  rw [Finset.sum_biUnion (fun {_} _ {_} _ hij => hdis _ _ hij)]
  have hterm (d : ℕ) :
      (∑ P ∈ primes (ZMod 3) d, ((3 : ℝ) ^ P.natDegree - 1)⁻¹ ^ 2 * (2 : ℝ) ^ P.natDegree) ≤
        if d = 0 then 0 else if d = 1 then 3 / 2 else (9 / 16 : ℝ) * (2 / 3 : ℝ) ^ (d - 2) := by
    by_cases h0 : d = 0
    · subst h0
      have hEmpty : primes (ZMod 3) 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro P hP
        exact (Nat.ne_of_gt (irreducible_natDegree_pos (mem_primes_iff.mp hP).2.2))
          (mem_primes_iff.mp hP).2.1
      simp [hEmpty]
    · rw [ite_eq_right h0]
      have hconst :
          (∑ P ∈ primes (ZMod 3) d, ((3 : ℝ) ^ P.natDegree - 1)⁻¹ ^ 2 * (2 : ℝ) ^ P.natDegree) =
            ((primes (ZMod 3) d).card : ℝ) * (((3 : ℝ) ^ d - 1)⁻¹ ^ 2 * (2 : ℝ) ^ d) := by
        trans (∑ _P ∈ primes (ZMod 3) d, (((3 : ℝ) ^ d - 1)⁻¹ ^ 2 * (2 : ℝ) ^ d))
        · apply Finset.sum_congr rfl
          intro P hP
          rw [(mem_primes_iff.mp hP).2.1]
        · simp [nsmul_eq_mul]
      rw [hconst]
      have hcard : ((primes (ZMod 3) d).card : ℝ) ≤ (3 : ℝ) ^ d := by
        exact_mod_cast primes_card_le_pow d
      by_cases h1 : d = 1
      · subst h1
        rw [ite_eq_left rfl]
        have : (3 : ℝ) ^ 1 * (((3 : ℝ) ^ 1 - 1)⁻¹ ^ 2 * (2 : ℝ) ^ 1) = 3 / 2 := by norm_num
        calc
          _ ≤ (3 : ℝ) ^ 1 * (((3 : ℝ) ^ 1 - 1)⁻¹ ^ 2 * (2 : ℝ) ^ 1) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 3 / 2 := this
      · rw [ite_eq_right h1]
        have hd2 : 2 ≤ d := by omega
        let j := d - 2
        have hdj : d = j + 2 := by omega
        have hx : (9 : ℝ) ≤ (3 : ℝ) ^ d := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hd2
          linarith [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num]
        have hp : 0 < (3 : ℝ) ^ d - 1 := by linarith
        have hq : 0 < (3 : ℝ) ^ d := by linarith
        have hinv : ((3 : ℝ) ^ d - 1)⁻¹ ≤ (9 / 8 : ℝ) / (3 : ℝ) ^ d := by
          rw [inv_eq_one_div, div_le_div_iff₀ hp hq]
          linarith
        have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hinv 2
        calc
          ((primes (ZMod 3) d).card : ℝ) * (((3 : ℝ) ^ d - 1)⁻¹ ^ 2 * (2 : ℝ) ^ d)
              ≤ (3 : ℝ) ^ d * (((3 : ℝ) ^ d - 1)⁻¹ ^ 2 * (2 : ℝ) ^ d) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ (3 : ℝ) ^ d * (((9 / 8 : ℝ) / (3 : ℝ) ^ d) ^ 2 * (2 : ℝ) ^ d) := by
                gcongr
          _ = (81 / 64 : ℝ) * ((2 / 3 : ℝ) ^ d) := by
                rw [div_pow, div_pow (2 : ℝ) (3 : ℝ) d]
                have h3ne : (3 : ℝ) ^ d ≠ 0 := by positivity
                field_simp [h3ne]
                ring
          _ = (9 / 16 : ℝ) * (2 / 3 : ℝ) ^ j := by
                rw [hdj, pow_add]
                ring
  calc
    _ ≤ ∑ d ∈ Finset.range (B + 1),
          (if d = 0 then (0 : ℝ) else if d = 1 then 3 / 2 else (9 / 16 : ℝ) * (2 / 3 : ℝ) ^ (d - 2)) :=
      Finset.sum_le_sum fun d _ => hterm d
    _ ≤ 51 / 16 := by
      cases B with
      | zero => simp; norm_num
      | succ B' =>
        rw [Finset.sum_range_succ']
        simp only [ite_true, add_zero]
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_ne_zero, ite_false, ite_true]
        have hgeo :
            (∑ k ∈ Finset.range B',
              (if k + 1 + 1 = 1 then (3 / 2 : ℝ) else (9 / 16 : ℝ) * (2 / 3 : ℝ) ^ (k + 1 + 1 - 2))) =
              (27 / 16 : ℝ) * (1 - (2 / 3 : ℝ) ^ B') := by
          have hclean :
              (∑ k ∈ Finset.range B',
                (if k + 1 + 1 = 1 then (3 / 2 : ℝ) else (9 / 16 : ℝ) * (2 / 3 : ℝ) ^ (k + 1 + 1 - 2))) =
                (9 / 32 : ℝ) * ∑ k ∈ Finset.range B', (2 : ℝ) / 3 ^ 0 * (2 / 3 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            have h2 : k + 1 + 1 ≠ 1 := by omega
            have h3 : k + 1 + 1 - 2 = k := by omega
            rw [ite_eq_right h2, h3]
            ring
          rw [hclean, geometric_two_thirds B']
          ring
        rw [hgeo]
        nlinarith [show 0 ≤ (2 / 3 : ℝ) ^ B' by positivity]

private theorem sum_small_deg_tilted_le (B : ℕ) :
    (∑ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
      if P.natDegree ≤ 3 then ((3 : ℝ) ^ P.natDegree - 1)⁻¹ * (2 : ℝ) ^ P.natDegree else 0) ≤
      3 + 9 / 2 + 108 / 13 := by
  have hdis (i j : ℕ) (hij : i ≠ j) : Disjoint (primes (ZMod 3) i) (primes (ZMod 3) j) := by
    apply Finset.disjoint_left.mpr
    intro P hi hj
    exact hij ((mem_primes_iff.mp hi).2.1.symm.trans (mem_primes_iff.mp hj).2.1)
  unfold AdjacentDegreeExceptionalSet.EulerProduct.primesThrough
  rw [Finset.sum_biUnion (fun {_} _ {_} _ hij => hdis _ _ hij)]
  have hinner (d : ℕ) :
      (∑ P ∈ primes (ZMod 3) d,
        if P.natDegree ≤ 3 then ((3 : ℝ) ^ P.natDegree - 1)⁻¹ * (2 : ℝ) ^ P.natDegree else 0) =
        if d ≤ 3 then ∑ _P ∈ primes (ZMod 3) d, ((3 : ℝ) ^ d - 1)⁻¹ * (2 : ℝ) ^ d else 0 := by
    by_cases hd : d ≤ 3
    · rw [ite_eq_left hd]
      apply Finset.sum_congr rfl
      intro P hP
      have hPd := (mem_primes_iff.mp hP).2.1
      rw [hPd, ite_eq_left hd]
    · rw [ite_eq_right hd]
      apply Finset.sum_eq_zero
      intro P hP
      rw [ite_eq_right (by rw [(mem_primes_iff.mp hP).2.1]; exact hd)]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hsub :
      (∑ d ∈ (Finset.range (B + 1)).filter (fun d => d ≤ 3),
        ∑ _P ∈ primes (ZMod 3) d, ((3 : ℝ) ^ d - 1)⁻¹ * (2 : ℝ) ^ d) ≤
        ∑ d ∈ Finset.range 4, ∑ _P ∈ primes (ZMod 3) d, ((3 : ℝ) ^ d - 1)⁻¹ * (2 : ℝ) ^ d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hd).2; omega)
    · intro d _ _
      apply Finset.sum_nonneg
      intro P hP
      have hpos := irreducible_natDegree_pos (mem_primes_iff.mp hP).2.2
      have hPd := (mem_primes_iff.mp hP).2.1
      have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ d := by
        simpa only [pow_one] using
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show 1 ≤ d from hPd ▸ hpos)
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (by positivity)
  refine hsub.trans ?_
  have hEmpty0 : primes (ZMod 3) 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    exact (Nat.ne_of_gt (irreducible_natDegree_pos (mem_primes_iff.mp hP).2.2))
      (mem_primes_iff.mp hP).2.1
  have hc1 : ((primes (ZMod 3) 1).card : ℝ) ≤ 3 := by
    exact_mod_cast (primes_card_le_pow 1)
  have hc2 : ((primes (ZMod 3) 2).card : ℝ) ≤ 9 := by
    exact_mod_cast (primes_card_le_pow 2)
  have hc3 : ((primes (ZMod 3) 3).card : ℝ) ≤ 27 := by
    exact_mod_cast (primes_card_le_pow 3)
  have hrange4 :
      (∑ d ∈ Finset.range 4, ∑ _P ∈ primes (ZMod 3) d, ((3 : ℝ) ^ d - 1)⁻¹ * (2 : ℝ) ^ d) =
        ((primes (ZMod 3) 1).card : ℝ) * (((3 : ℝ) ^ 1 - 1)⁻¹ * (2 : ℝ) ^ 1) +
        ((primes (ZMod 3) 2).card : ℝ) * (((3 : ℝ) ^ 2 - 1)⁻¹ * (2 : ℝ) ^ 2) +
        ((primes (ZMod 3) 3).card : ℝ) * (((3 : ℝ) ^ 3 - 1)⁻¹ * (2 : ℝ) ^ 3) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hEmpty0, Finset.sum_empty]
    simp only [Finset.sum_const, nsmul_eq_mul, zero_add]
  rw [hrange4]
  norm_num
  nlinarith

private theorem prod_dvd_of_distinct_monic_irred (D : Finset TernaryPoly)
    (F : TernaryPoly) (hD : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P ∣ F) :
    (∏ P ∈ D, P) ∣ F := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert P D hPD ih =>
    have hP := hD P (Finset.mem_insert_self _ _)
    have hD' : ∀ Q ∈ D, Q.Monic ∧ Irreducible Q ∧ Q ∣ F :=
      fun Q hQ => hD Q (Finset.mem_insert_of_mem hQ)
    have hcop : IsCoprime P (∏ Q ∈ D, Q) := by
      refine IsCoprime.prod_right fun Q hQ => ?_
      have hne : P ≠ Q := fun h => hPD (h ▸ hQ)
      by_contra hnc
      have hd := (Irreducible.dvd_iff_not_isCoprime hP.2.1).mpr hnc
      exact hne (eq_of_monic_of_associated hP.1 (hD' Q hQ).1
        (hP.2.1.associated_of_dvd (hD' Q hQ).2.1 hd))
    rw [Finset.prod_insert hPD]
    exact hcop.mul_dvd hP.2.2 (ih hD')

private theorem sum_large_divisor_deg_le {n B : ℕ} {F : TernaryPoly}
    (hF : F ∈ monics (ZMod 3) n) :
    (∑ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
      if ¬ P.natDegree ≤ 3 ∧ P ∣ F then (P.natDegree : ℝ) / 12 else 0) ≤ (n : ℝ) / 12 := by
  obtain ⟨hFm, hFd⟩ := mem_monics_iff.mp hF
  let D := (AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B).filter (fun P => ¬ P.natDegree ≤ 3 ∧ P ∣ F)
  have hD : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P ∣ F := by
    intro P hP
    obtain ⟨hmem, _, hdvd⟩ := Finset.mem_filter.mp hP
    obtain ⟨hm, hi, _⟩ := (AdjacentDegreeExceptionalSet.EulerProduct.mem_primesThrough P B).mp hmem
    exact ⟨hm, hi, hdvd⟩
  have hprod_dvd : (∏ P ∈ D, P) ∣ F := prod_dvd_of_distinct_monic_irred D F hD
  have hdeg_le : (∑ P ∈ D, P.natDegree) ≤ n := by
    rw [← natDegree_prod_monic D (fun P hP => (hD P hP).1), ← hFd]
    exact natDegree_le_of_dvd hprod_dvd hFm.ne_zero
  rw [← Finset.sum_filter, ← Finset.sum_div]
  change ((∑ P ∈ D, (P.natDegree : ℝ)) / 12) ≤ (n : ℝ) / 12
  have hcast : (∑ P ∈ D, (P.natDegree : ℝ)) ≤ (n : ℝ) := by
    exact_mod_cast hdeg_le
  linarith

private theorem tilted_sum_budget {n : ℕ} {F : TernaryPoly} (hF : F ∈ monics (ZMod 3) n) :
    (∑ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough (adjacentCutoff n),
      |AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F P| * (2 : ℝ) ^ P.natDegree) ≤ 26 + (n : ℝ) / 12 := by
  let B := adjacentCutoff n
  have hpt : ∀ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
      |AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F P| * (2 : ℝ) ^ P.natDegree ≤
        ((3 : ℝ) ^ P.natDegree - 1)⁻¹ ^ 2 * (2 : ℝ) ^ P.natDegree +
        (if P.natDegree ≤ 3 then ((3 : ℝ) ^ P.natDegree - 1)⁻¹ * (2 : ℝ) ^ P.natDegree else 0) +
        (if ¬ P.natDegree ≤ 3 ∧ P ∣ F then (P.natDegree : ℝ) / 12 else 0) := by
    intro P hP
    obtain ⟨_, hPi, _⟩ := (AdjacentDegreeExceptionalSet.EulerProduct.mem_primesThrough P B).mp hP
    have hpos : 1 ≤ P.natDegree := irreducible_natDegree_pos hPi
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ P.natDegree := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hpos
    have hsub_pos : 0 < (3 : ℝ) ^ P.natDegree - 1 := by linarith
    have hinv_nn : 0 ≤ ((3 : ℝ) ^ P.natDegree - 1)⁻¹ := inv_nonneg.mpr hsub_pos.le
    have hsq_nn : 0 ≤ ((3 : ℝ) ^ P.natDegree - 1)⁻¹ ^ 2 * (2 : ℝ) ^ P.natDegree := by positivity
    unfold AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement AdjacentDegreeExceptionalSet.EulerProduct.primeLoss
    by_cases hPF : P ∣ F
    · rw [ite_eq_left hPF, abs_of_nonneg hinv_nn]
      by_cases h3d : P.natDegree ≤ 3
      · rw [ite_eq_left h3d, ite_eq_right (by tauto)]
        linarith
      · rw [ite_eq_right h3d, ite_eq_left ⟨h3d, hPF⟩]
        have h4 : 4 ≤ P.natDegree := by omega
        linarith [two_pow_div_sub_one_le_deg_div_twelve h4]
    · rw [ite_eq_right hPF, abs_neg, abs_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ (if P.natDegree ≤ 3 then ((3 : ℝ) ^ P.natDegree - 1)⁻¹ * (2 : ℝ) ^ P.natDegree else 0) := by
        split_ifs
        · positivity
        · exact le_rfl
      have h2 : 0 ≤ (if ¬ P.natDegree ≤ 3 ∧ P ∣ F then (P.natDegree : ℝ) / 12 else 0) := by
        split_ifs
        · positivity
        · exact le_rfl
      linarith
  calc
    _ ≤ ∑ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
          (((3 : ℝ) ^ P.natDegree - 1)⁻¹ ^ 2 * (2 : ℝ) ^ P.natDegree +
          (if P.natDegree ≤ 3 then ((3 : ℝ) ^ P.natDegree - 1)⁻¹ * (2 : ℝ) ^ P.natDegree else 0) +
          (if ¬ P.natDegree ≤ 3 ∧ P ∣ F then (P.natDegree : ℝ) / 12 else 0)) :=
      Finset.sum_le_sum hpt
    _ = (∑ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
            ((3 : ℝ) ^ P.natDegree - 1)⁻¹ ^ 2 * (2 : ℝ) ^ P.natDegree) +
          (∑ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
            if P.natDegree ≤ 3 then ((3 : ℝ) ^ P.natDegree - 1)⁻¹ * (2 : ℝ) ^ P.natDegree else 0) +
          (∑ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
            if ¬ P.natDegree ≤ 3 ∧ P ∣ F then (P.natDegree : ℝ) / 12 else 0) := by
      simp only [Finset.sum_add_distrib]
    _ ≤ 51 / 16 + (3 + 9 / 2 + 108 / 13) + (n : ℝ) / 12 := by
      linarith [sum_loss_tilted_le B, sum_small_deg_tilted_le B,
        sum_large_divisor_deg_le (B := B) hF]
    _ ≤ 26 + (n : ℝ) / 12 := by linarith

/-- Uniform lower bound `1 / 8 ≤ adjacentTruncatedSeries (adjacentCutoff n) F` for `180 ≤ n`. -/
theorem adjacent_step2_truncated_series_lower {n : ℕ} (hn : 180 ≤ n)
    (F : TernaryPoly) (hF : F ∈ monics (ZMod 3) n) :
    (1 : ℝ) / 8 ≤ adjacentTruncatedSeries (adjacentCutoff n) F := by
  let B := adjacentCutoff n
  have hB : n ≤ 2 * B + 2 := by dsimp [B, adjacentCutoff]; omega
  have hfull : (1 : ℝ) / 4 ≤ ∏ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B, (1 + AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F P) :=
    (by norm_num : (1 : ℝ) / 4 ≤ 135 / 512).trans (AdjacentDegreeExceptionalSet.EulerProduct.primesThrough_product_lower F B)
  have htilt :
      (∏ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
        (1 + |AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F P| * (2 : ℝ) ^ P.natDegree)) ≤
        Real.exp (26 + (n : ℝ) / 12) :=
    AdjacentDegreeExceptionalSet.EulerProduct.tiltedEulerBound _ _ (26 + (n : ℝ) / 12)
      (fun P _ => by positivity) (tilted_sum_budget hF)
  have htail := AdjacentDegreeExceptionalSet.EulerProduct.finiteDegreeTail (AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B)
    (AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F) Polynomial.natDegree B
  exact AdjacentDegreeExceptionalSet.EulerProduct.truncatedSeriesLower n B
    (∏ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B, (1 + AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F P))
    (adjacentTruncatedSeries B F)
    (∏ P ∈ AdjacentDegreeExceptionalSet.EulerProduct.primesThrough B,
      (1 + |AdjacentDegreeExceptionalSet.EulerProduct.primeIncrement F P| * (2 : ℝ) ^ P.natDegree))
    hB hn hfull htilt htail

/-- Main Step 2 theorem matching `AdjacentMainVariance.adjacent_step2_inverse_series` verbatim. -/
theorem adjacent_step2_inverse_series {n : ℕ} (hn : 180 ≤ n) (s : AdjacentPrincipalSpectrum n) :
    ∀ F ∈ monics (ZMod 3) n,
      adjacentInverseMain n s.upper s.lower (adjacentTarget n F) =
        (3 : ℝ) ^ (n - 1) * adjacentTruncatedSeries (adjacentCutoff n) F ∧
      (1 : ℝ) / 8 ≤ adjacentTruncatedSeries (adjacentCutoff n) F := by
  intro F hF
  exact ⟨adjacent_step2_inverse_eq hn s F hF, adjacent_step2_truncated_series_lower hn F hF⟩

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_step2_complex_inverse_eq
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_step2_main_fourier
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_step2_truncated_series_lower
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_step2_inverse_series
