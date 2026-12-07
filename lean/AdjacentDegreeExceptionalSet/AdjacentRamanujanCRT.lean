/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.QuotientPhase
public import AdjacentDegreeExceptionalSet.Core.CrtSplit
public import AdjacentDegreeExceptionalSet.TotientMass
public import AdjacentDegreeExceptionalSet.EulerCutoff

/-!
# Ramanujan sums and the Chinese remainder theorem

These lemmas apply the quotient phase and Chinese remainder decomposition
to monic polynomials over `ZMod 3`. They include the modulus-one case.
-/

@[expose] public section

open scoped BigOperators
open Polynomial UniqueFactorizationMonoid
open AdjacentDegreeExceptionalSet AdjacentDegreeExceptionalSet.ArithmeticEuler

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section
open Classical

set_option maxHeartbeats 800000

/-- Multiplying both numerator and monic denominator by a monic polynomial
preserves the coefficient of `X⁻¹` in the quotient expansion. -/
theorem coefficient_mul_monic {K : Type*} [Field K]
    {A M N : K[X]} (hM : M.Monic) (hN : N.Monic)
    (hpos : 0 < M.natDegree)
    (hA : A.degree < M.degree) :
    (A * N).coeff ((M * N).natDegree - 1) =
      A.coeff (M.natDegree - 1) := by
  rw [natDegree_mul hM.ne_zero hN.ne_zero]
  by_cases h : A.coeff (M.natDegree - 1) = 0
  · rw [h]
    by_cases hzero : A = 0
    · simp [hzero]
    apply coeff_eq_zero_of_natDegree_lt
    have hdeg : A.natDegree < M.natDegree := by
      rwa [degree_eq_natDegree hzero, degree_eq_natDegree hM.ne_zero,
        Nat.cast_lt] at hA
    have hs : A.natDegree < M.natDegree - 1 := by
      by_contra! hle
      have he : A.natDegree = M.natDegree - 1 := by omega
      rw [← he, coeff_natDegree] at h
      exact leadingCoeff_ne_zero.mpr hzero h
    rw [natDegree_mul hzero hN.ne_zero]
    omega
  · have hzero : A ≠ 0 := by
      intro he
      simp [he] at h
    have hdeg : A.natDegree < M.natDegree := by
      rwa [degree_eq_natDegree hzero, degree_eq_natDegree hM.ne_zero,
        Nat.cast_lt] at hA
    have he : A.natDegree = M.natDegree - 1 := by
      have := le_natDegree_of_ne_zero h
      omega
    rw [show M.natDegree + N.natDegree - 1 = A.natDegree + N.natDegree by omega,
      coeff_mul_degree_add_degree, hN.leadingCoeff, mul_one,
      ← (coeff_natDegree : A.coeff A.natDegree = A.leadingCoeff), he]

/-- An explicit CRT reconstruction decomposes the top coefficient phase. -/
theorem crt_top_coefficient {K I : Type*} [Field K]
    (s : Finset I) (G A : K[X]) (P Q R : I → K[X])
    (hG : G.Monic)
    (hP : ∀ i ∈ s, (P i).Monic)
    (hQ : ∀ i ∈ s, (Q i).Monic)
    (hpos : ∀ i ∈ s, 0 < (P i).natDegree)
    (hfactor : ∀ i ∈ s, G = P i * Q i)
    (hR : ∀ i ∈ s, (R i).degree < (P i).degree)
    (hreconstruct : G ∣ A - ∑ i ∈ s, R i * Q i) :
    (A %ₘ G).coeff (G.natDegree - 1) =
      ∑ i ∈ s, (R i).coeff ((P i).natDegree - 1) := by
  rw [modByMonic_eq_of_dvd_sub hG hreconstruct]
  have hr (i : I) (hi : i ∈ s) :
      (R i * Q i) %ₘ G = R i * Q i := by
    apply (modByMonic_eq_self_iff hG).mpr
    simp only [hfactor i hi, degree_mul]
    exact WithBot.add_lt_add_right (by simpa using (hQ i hi).ne_zero) (hR i hi)
  change ((modByMonicHom G) (∑ i ∈ s, R i * Q i)).coeff _ = _
  rw [map_sum]
  change Polynomial.lcoeff K _ (∑ i ∈ s, modByMonicHom G (R i * Q i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lcoeff_apply, modByMonicHom_apply, hr i hi, hfactor i hi]
  exact coefficient_mul_monic (hP i hi) (hQ i hi) (hpos i hi) (hR i hi)

def polynomialProductCRT {K I : Type*} [Field K] [Fintype I]
    (P : I → K[X]) (h : Pairwise (fun i j =>
      IsCoprime (Ideal.span ({P i} : Set K[X])) (Ideal.span ({P j} : Set K[X])))) :
    (K[X] ⧸ Ideal.span ({∏ i, P i} : Set K[X])) ≃+*
      ∀ i, K[X] ⧸ Ideal.span ({P i} : Set K[X]) :=
  (Ideal.quotEquivOfEq (by
    rw [← Ideal.prod_span_singleton, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp
    · intro i _ j _ hij
      exact h hij)).trans (Ideal.quotientInfRingEquivPiQuotient _ h)

theorem polynomialProductCRT_mk {K I : Type*} [Field K] [Fintype I]
    (P : I → K[X]) (h : Pairwise (fun i j =>
      IsCoprime (Ideal.span ({P i} : Set K[X])) (Ideal.span ({P j} : Set K[X]))))
    (A : K[X]) (i : I) :
    polynomialProductCRT P h (Ideal.Quotient.mk _ A) i = Ideal.Quotient.mk _ A := by
  simp only [polynomialProductCRT, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

theorem monic_irreducible_ideal_pairwise {K I : Type*} [Field K]
    (P : I → K[X]) (hinj : Function.Injective P)
    (hm : ∀ i, (P i).Monic) (hp : ∀ i, Irreducible (P i)) :
    Pairwise (fun i j =>
      IsCoprime (Ideal.span ({P i} : Set K[X])) (Ideal.span ({P j} : Set K[X]))) := by
  intro i j hij
  rw [Ideal.isCoprime_span_singleton_iff]
  by_contra hc
  have h := (Irreducible.dvd_iff_not_isCoprime (hp i)).mpr hc
  exact hij (hinj (eq_of_monic_of_associated (hm i) (hm j)
    ((hp i).associated_of_dvd (hp j) h)))

theorem crt_reconstruction_dvd {K I : Type*} [Field K] [Fintype I]
    (G A : K[X]) (P Q R : I → K[X])
    (crt : (K[X] ⧸ Ideal.span ({G} : Set K[X])) ≃+*
      ∀ i, K[X] ⧸ Ideal.span ({P i} : Set K[X]))
    (hcrt : ∀ p i, crt (Ideal.Quotient.mk _ p) i = Ideal.Quotient.mk _ p)
    (hlocal : ∀ i, P i ∣ A - R i * Q i)
    (hcross : ∀ i j, i ≠ j → P i ∣ Q j) :
    G ∣ A - ∑ i, R i * Q i := by
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply crt.injective
  funext i
  rw [hcrt, map_zero, Pi.zero_apply, map_sub, map_sum, Finset.sum_eq_single i]
  · simpa only [map_sub] using (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (hlocal i)))
  · intro j _ hji
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ((hcross i j hji.symm).trans (dvd_mul_left _ _)))
  · simp

theorem complement_inverse_dvd_iff {K : Type*} [Field K]
    {P Q c F : K[X]} (h : P ∣ 1 - c * Q) :
    P ∣ c * F ↔ P ∣ F := by
  constructor
  · intro hf
    have hd := dvd_mul_of_dvd_right h F
    have he := dvd_mul_of_dvd_left hf Q
    convert dvd_add hd he using 1 <;> ring
  · intro hf
    exact dvd_mul_of_dvd_right hf c

theorem sum_over_crt_units {I R : Type*} [Fintype I] [CommRing R]
    (S : I → Type*) [∀ i, CommRing (S i)] [Fintype Rˣ] [∀ i, Fintype (S i)ˣ]
    (crt : R ≃+* Π i, S i) (phase : Rˣ → ℂ) (localPhase : ∀ i, (S i)ˣ → ℂ)
    (hphase : ∀ x, phase x =
      ∏ i, localPhase i (MulEquiv.piUnits (Units.mapEquiv crt.toMulEquiv x) i)) :
    (∑ x, phase x) = ∏ i, ∑ y, localPhase i y := by
  let e : Rˣ ≃ (∀ i, (S i)ˣ) :=
    ((Units.mapEquiv crt.toMulEquiv).trans MulEquiv.piUnits).toEquiv
  calc
    _ = ∑ y : (∀ i, (S i)ˣ), ∏ i, localPhase i (y i) :=
      Fintype.sum_equiv e _ _ hphase
    _ = _ := by
      simpa using (Finset.prod_univ_sum
        (fun i => (Finset.univ : Finset (S i)ˣ)) localPhase).symm

theorem unit_phase_sum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ψ : AddChar G ℂ) :
    (∑ x ∈ (Finset.univ : Finset G).erase 0, ψ x) =
      if ψ = 1 then (Fintype.card G : ℂ) - 1 else -1 := by
  have he : (∑ x ∈ (Finset.univ : Finset G).erase 0, ψ x) + ψ 0 =
      ∑ x : G, ψ x := Finset.sum_erase_add _ _ (Finset.mem_univ _)
  rw [AddChar.map_zero_eq_one] at he
  by_cases hp : ψ = 1
  · rw [ite_eq_left hp]
    apply eq_sub_of_add_eq
    simpa [hp] using he
  · rw [AddChar.sum_eq_zero_of_ne_one hp] at he
    rw [ite_eq_right hp]
    linear_combination he

theorem field_unit_phase_sum {F : Type*} [CommRing F] [Nontrivial F] [Fintype F] [Fintype Fˣ]
    (hu : ∀ x : F, x ≠ 0 → IsUnit x)
    (ψ : AddChar F ℂ) :
    (∑ u : Fˣ, ψ (u : F)) =
      if ψ = 1 then (Fintype.card F : ℂ) - 1 else -1 := by
  rw [← unit_phase_sum ψ]
  apply Finset.sum_bij (s := Finset.univ) (t := (Finset.univ : Finset F).erase 0)
    (fun (u : Fˣ) _ => (u : F))
  · intro u _
    exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
  · intro u _ v _ huv
    exact Units.ext huv
  · intro x hx
    exact ⟨(hu x (Finset.mem_erase.mp hx).1).unit, Finset.mem_univ _, IsUnit.unit_spec _⟩
  · intros
    rfl

theorem ramanujan_factorization {I R : Type*} [Fintype I] [CommRing R]
    (S : I → Type*) [∀ i, CommRing (S i)] [∀ i, Nontrivial (S i)] [Fintype Rˣ]
    [∀ i, Fintype (S i)] [∀ i, Fintype (S i)ˣ]
    (hu : ∀ i (x : S i), x ≠ 0 → IsUnit x)
    (crt : R ≃+* Π i, S i) (phase : Rˣ → ℂ)
    (ψ : ∀ i, AddChar (S i) ℂ)
    (hphase : ∀ x, phase x =
      ∏ i, ψ i ((MulEquiv.piUnits (Units.mapEquiv crt.toMulEquiv x) i : (S i)ˣ) : S i)) :
    (∑ x, phase x) = ∏ i, if ψ i = 1 then (Fintype.card (S i) : ℂ) - 1 else -1 := by
  rw [sum_over_crt_units S crt phase (fun i u => ψ i u) hphase]
  simp_rw [field_unit_phase_sum (hu _)]

theorem squarefree_phase_on_polynomial {K I : Type*} [Field K] [Fintype I]
    (P Q c : I → K[X]) (hinj : Function.Injective P)
    (hm : ∀ i, (P i).Monic) (hp : ∀ i, Irreducible (P i))
    (hpos : ∀ i, 0 < (P i).natDegree)
    (hQ : ∀ i, (Q i).Monic)
    (hf : ∀ i, (∏ j, P j) = P i * Q i)
    (hcross : ∀ i j, i ≠ j → P i ∣ Q j)
    (hc : ∀ i, P i ∣ 1 - c i * Q i)
    (F A : K[X]) (ψ : AddChar K ℂ) :
    ψ.compAddMonoidHom (residueCoeff (∏ j, P j) F
      (monic_prod_of_monic _ _ fun j _ => hm j)) (Ideal.Quotient.mk _ A) =
    ∏ i, ψ.compAddMonoidHom (residueCoeff (P i) (c i * F) (hm i))
      (Ideal.Quotient.mk _ A) := by
  let G := ∏ i, P i
  let R (i : I) := ((c i * F) * A) %ₘ P i
  have hcrt := monic_irreducible_ideal_pairwise P hinj hm hp
  have hlocal (i : I) : P i ∣ F * A - R i * Q i := by
    have h1 := dvd_mul_of_dvd_right (hc i) (F * A)
    have h2 := dvd_mul_of_dvd_right (dvd_modByMonic_sub ((c i * F) * A) (P i)) (Q i)
    change P i ∣ F * A - (((c i * F) * A) %ₘ P i) * Q i
    convert dvd_sub h1 h2 using 1 <;> ring
  have hrec := crt_reconstruction_dvd G (F * A) P Q R
    (polynomialProductCRT P hcrt) (polynomialProductCRT_mk P hcrt) hlocal hcross
  change ψ (((F * A) %ₘ G).coeff (G.natDegree - 1)) =
    ∏ i, ψ ((R i).coeff ((P i).natDegree - 1))
  rw [crt_top_coefficient Finset.univ G (F * A) P Q R
    (monic_prod_of_monic _ _ fun j _ => hm j)
    (fun i _ => hm i) (fun i _ => hQ i) (fun i _ => hpos i)
    (fun i _ => hf i) (fun i _ => degree_modByMonic_lt _ (hm i)) hrec]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem squarefree_ramanujan_product {K I : Type*} [Field K] [Fintype I]
    (P Q c : I → K[X]) (hinj : Function.Injective P)
    (hm : ∀ i, (P i).Monic) (hp : ∀ i, Irreducible (P i))
    (hpos : ∀ i, 0 < (P i).natDegree)
    (hQ : ∀ i, (Q i).Monic)
    (hf : ∀ i, (∏ j, P j) = P i * Q i)
    (hcross : ∀ i j, i ≠ j → P i ∣ Q j)
    (hc : ∀ i, P i ∣ 1 - c i * Q i)
    (F : K[X]) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    [Fintype (K[X] ⧸ Ideal.span ({∏ j, P j} : Set K[X]))ˣ]
    [∀ i, Nontrivial (K[X] ⧸ Ideal.span ({P i} : Set K[X]))]
    (hu : ∀ i (x : K[X] ⧸ Ideal.span ({P i} : Set K[X])), x ≠ 0 → IsUnit x)
    [∀ i, Decidable (P i ∣ F)]
    [∀ i, Fintype (K[X] ⧸ Ideal.span ({P i} : Set K[X]))]
    [∀ i, Fintype (K[X] ⧸ Ideal.span ({P i} : Set K[X]))ˣ] :
    (∑ u : (K[X] ⧸ Ideal.span ({∏ j, P j} : Set K[X]))ˣ,
      ψ.compAddMonoidHom (residueCoeff (∏ j, P j) F
        (monic_prod_of_monic _ _ fun j _ => hm j)) u) =
      ∏ i, if P i ∣ F then
        (Fintype.card (K[X] ⧸ Ideal.span ({P i} : Set K[X])) : ℂ) - 1 else -1 := by
  let crt := polynomialProductCRT P (monic_irreducible_ideal_pairwise P hinj hm hp)
  let localPhase i := ψ.compAddMonoidHom (residueCoeff (P i) (c i * F) (hm i))
  have he := ramanujan_factorization (fun i => K[X] ⧸ Ideal.span ({P i} : Set K[X])) hu crt
    (fun u => ψ.compAddMonoidHom (residueCoeff (∏ j, P j) F
      (monic_prod_of_monic _ _ fun j _ => hm j)) u) localPhase (by
        intro u
        obtain ⟨A, hA⟩ := Ideal.Quotient.mk_surjective u.val
        change ψ.compAddMonoidHom (residueCoeff _ F _) u.val = ∏ i, localPhase i (crt u.val i)
        rw [← hA]
        simp only [crt, polynomialProductCRT_mk]
        exact squarefree_phase_on_polynomial P Q c hinj hm hp hpos hQ hf hcross hc F A ψ)
  rw [he]
  apply Finset.prod_congr rfl
  intro i _
  simp only [show localPhase i = 1 ↔ P i ∣ F from
    (quotient_phase_principal_iff _ _ (hm i) (hpos i) ψ hψ).trans
      (complement_inverse_dvd_iff (hc i))]

/-- Translation by a square-zero element permutes the units. -/
def squareZeroUnitShift {R : Type*} [CommRing R]
    (z : R) (hz : z * z = 0) : Rˣ ≃ Rˣ where
  toFun u := ((show IsUnit ((u : R) + z) from by
    refine ⟨⟨(u : R) + z, ↑u⁻¹ - z * ↑u⁻¹ * ↑u⁻¹, ?_, ?_⟩, rfl⟩
    · linear_combination
        (1 - z * ↑u⁻¹) * u.val_inv + (-↑u⁻¹ * ↑u⁻¹) * hz
    · rw [mul_comm]
      linear_combination
        (1 - z * ↑u⁻¹) * u.val_inv + (-↑u⁻¹ * ↑u⁻¹) * hz)).unit
  invFun u := ((show IsUnit ((u : R) - z) from by
    refine ⟨⟨(u : R) - z, ↑u⁻¹ + z * ↑u⁻¹ * ↑u⁻¹, ?_, ?_⟩, rfl⟩
    · linear_combination
        (1 + z * ↑u⁻¹) * u.val_inv + (-↑u⁻¹ * ↑u⁻¹) * hz
    · rw [mul_comm]
      linear_combination
        (1 + z * ↑u⁻¹) * u.val_inv + (-↑u⁻¹ * ↑u⁻¹) * hz)).unit
  left_inv u := by
    apply Units.ext
    simp
  right_inv u := by
    apply Units.ext
    simp

theorem unit_sum_eq_zero_of_square_zero_phase {R : Type*} [CommRing R]
    [Fintype Rˣ] (ψ : AddChar R ℂ) (z : R) (hz : z * z = 0)
    (hp : ψ z ≠ 1) :
    (∑ u : Rˣ, ψ (u : R)) = 0 := by
  let total := ∑ u : Rˣ, ψ (u : R)
  have h : ψ z * total = total := by
    calc
      _ = ∑ u : Rˣ, ψ ((u : R) + z) := by
        simp only [total, Finset.mul_sum, AddChar.map_add_eq_mul, mul_comm]
      _ = _ := Fintype.sum_equiv (squareZeroUnitShift z hz) _ _
        (fun u => by simp [squareZeroUnitShift])
  apply (mul_eq_zero.mp (show (ψ z - 1) * total = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hp)

theorem ramanujan_zero_of_repeated_factor {K : Type*} [Field K]
    (P Q A : K[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hpos : 0 < P.natDegree) (hPQ : P ∣ Q) (hPA : ¬ P ∣ A)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    [Fintype (K[X] ⧸ Ideal.span ({P * Q} : Set K[X]))ˣ] :
    (∑ u : (K[X] ⧸ Ideal.span ({P * Q} : Set K[X]))ˣ,
      ψ.compAddMonoidHom (residueCoeff (P * Q) A (hP.mul hQ)) u) = 0 := by
  obtain ⟨b, hb⟩ := hPQ
  let B := A %ₘ P
  have hB : B ≠ 0 := fun h => hPA ((modByMonic_eq_zero_iff_dvd hP).mp h)
  have hdeg : B.natDegree < P.natDegree :=
    natDegree_modByMonic_lt _ hP (fun he => by simp [he] at hpos)
  obtain ⟨C, hC⟩ := residue_phase_nonprincipal hP hB hdeg ψ hψ
  let z := Ideal.Quotient.mk (Ideal.span ({P * Q} : Set K[X])) (C * Q)
  apply unit_sum_eq_zero_of_square_zero_phase _ z
  · change z * z = 0
    dsimp only [z]
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨C * C * b, ?_⟩
    rw [hb]
    ring
  · change ψ (((A * (C * Q)) %ₘ (P * Q)).coeff ((P * Q).natDegree - 1)) ≠ 1
    let R := (B * C) %ₘ P
    have hAR : P ∣ A * C - R := by
      have h1 : P ∣ A * C - B * C := by
        rw [← sub_mul]
        exact dvd_mul_of_dvd_left (by simpa only [B, neg_sub] using
          (dvd_neg.mpr (dvd_modByMonic_sub A P))) _
      have h2 : P ∣ R - B * C := dvd_modByMonic_sub _ _
      convert dvd_sub h1 h2 using 1 <;> ring
    have hrem : (A * (C * Q)) %ₘ (P * Q) = R * Q := by
      have hd : P * Q ∣ A * (C * Q) - R * Q := by
        obtain ⟨d, hd⟩ := hAR
        refine ⟨d, ?_⟩
        rw [show A * (C * Q) - R * Q = (A * C - R) * Q by ring, hd]
        ring
      rw [modByMonic_eq_of_dvd_sub (hP.mul hQ) hd]
      apply (modByMonic_eq_self_iff (hP.mul hQ)).mpr
      simp only [degree_mul]
      exact WithBot.add_lt_add_right (by simpa using hQ.ne_zero)
        (degree_modByMonic_lt _ hP)
    rw [hrem, coefficient_mul_monic hP hQ hpos (degree_modByMonic_lt _ hP)]
    exact hC

/-! ### Concrete `(ZMod 3)[X]` specializations (including `G = 1`) -/

theorem monic_irreducible_normalizedFactors {P : Poly (ZMod 3)}
    (hPm : P.Monic) (hPi : Irreducible P) :
    normalizedFactors P = {P} := by
  have hnf := UniqueFactorizationMonoid.normalizedFactors_irreducible hPi
  have hmem : normalize P ∈ normalizedFactors P := by
    rw [hnf]
    exact Multiset.mem_singleton_self _
  have hmon : (normalize P).Monic :=
    ((Polynomial.mem_normalizedFactors_iff hPm.ne_zero).mp hmem).2.1
  have hnorm : normalize P = P :=
    eq_of_monic_of_associated hmon hPm (normalize_associated P)
  rw [hnf, hnorm]

theorem normalizedFactors_prod_monic_irred (T : Finset (Poly (ZMod 3)))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    normalizedFactors (∏ P ∈ T, P) = T.val := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P T hPT ih =>
    have hPm : P.Monic := (hT P (Finset.mem_insert_self _ _)).1
    have hPi : Irreducible P := (hT P (Finset.mem_insert_self _ _)).2
    have hT' : ∀ Q ∈ T, Q.Monic ∧ Irreducible Q :=
      fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    have hprodM : (∏ Q ∈ T, Q).Monic :=
      monic_prod_of_monic _ _ fun Q hQ => (hT' Q hQ).1
    rw [Finset.prod_insert hPT, Finset.insert_val_of_notMem hPT,
      UniqueFactorizationMonoid.normalizedFactors_mul hPm.ne_zero hprodM.ne_zero,
      monic_irreducible_normalizedFactors hPm hPi, ih hT', Multiset.singleton_add]

theorem squarefree_prod_monic_irred (T : Finset (Poly (ZMod 3)))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    Squarefree (∏ P ∈ T, P) := by
  have hM : (∏ P ∈ T, P).Monic := monic_prod_of_monic _ _ fun P hP => (hT P hP).1
  rw [squarefree_iff_nodup_normalizedFactors hM.ne_zero,
    normalizedFactors_prod_monic_irred T hT]
  exact T.nodup

theorem normalizedFactors_toFinset_prod_monic_irred (T : Finset (Poly (ZMod 3)))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    (normalizedFactors (∏ P ∈ T, P)).toFinset = T := by
  rw [normalizedFactors_prod_monic_irred T hT]
  ext P
  simp

theorem prod_normalizedFactors_toFinset_of_squarefree {G : Poly (ZMod 3)}
    (hG : G.Monic) (hsq : Squarefree G) :
    (∏ P ∈ (normalizedFactors G).toFinset, P) = G := by
  have hn : (normalizedFactors G).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hG.ne_zero).mp hsq
  unfold Finset.prod
  change ((normalizedFactors G).toFinset.val.map id).prod = G
  rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
  simpa [hG.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors G

theorem natDegree_prod_monic (T : Finset (Poly (ZMod 3)))
    (hm : ∀ P ∈ T, P.Monic) :
    (∏ P ∈ T, P).natDegree = ∑ P ∈ T, P.natDegree := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P T hPT ih =>
    have hmT : ∀ Q ∈ T, Q.Monic := fun Q hQ => hm Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPT, Finset.sum_insert hPT,
      (hm P (Finset.mem_insert_self _ _)).natDegree_mul (monic_prod_of_monic _ _ hmT), ih hmT]

/-- Explicit unit count for a product of distinct monic irreducibles over `ZMod 3`,
including `T = ∅` (`G = 1`, count `1`). -/
theorem adjacent_totient_prod_monic_irred (T : Finset (Poly (ZMod 3)))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    Nat.card (Residue (ZMod 3) (∏ P ∈ T, P))ˣ = ∏ P ∈ T, (3 ^ P.natDegree - 1) := by
  let G := ∏ P ∈ T, P
  have hG : G.Monic := monic_prod_of_monic _ _ fun P hP => (hT P hP).1
  have hsq : Squarefree G := squarefree_prod_monic_irred T hT
  have hn : (normalizedFactors G).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hG.ne_zero).mp hsq
  have hexp (i : HayesCharacterEstimates.factorIndices G) : HayesCharacterEstimates.factorExp G i = 1 := by
    have hi : HayesCharacterEstimates.factorPoly G i ∈ normalizedFactors G :=
      Multiset.mem_toFinset.mp i.property
    exact (Multiset.nodup_iff_count_le_one.mp hn _).antisymm (Multiset.count_pos.mpr hi)
  have h := HayesCharacterEstimates.polynomial_crt_unit_split_count_explicit G 0 hG.ne_zero
  have hleft : Nat.card {u : (AdjoinRoot G)ˣ //
      IsUnit (AdjoinRoot.mk G 0 - (u : AdjoinRoot G))} =
      Nat.card (AdjoinRoot G)ˣ := by
    apply Nat.card_congr
    exact
      { toFun := Subtype.val
        invFun := fun u => ⟨u, by simpa using u.isUnit.neg⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hleft] at h
  change Nat.card (AdjoinRoot G)ˣ = _
  rw [h]
  simp only [hexp, Nat.sub_self, mul_zero, pow_zero, one_mul, map_zero, ite_true, ZMod.card]
  have htf : (normalizedFactors G).toFinset = T :=
    normalizedFactors_toFinset_prod_monic_irred T hT
  change (∏ i ∈ (normalizedFactors G).toFinset.attach, (3 ^ i.val.natDegree - 1)) = _
  rw [Finset.prod_attach (normalizedFactors G).toFinset (fun P => 3 ^ P.natDegree - 1), htf]

/-- Squarefree Ramanujan sum over `(Residue (ZMod 3) G)ˣ` for `G = ∏ P ∈ T, P`
(including `T = ∅`, `G = 1`). -/
theorem adjacent_squarefree_ramanujan_sum (T : Finset (Poly (ZMod 3)))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P)
    (F : Poly (ZMod 3)) (psi : AddChar (ZMod 3) ℂ) (hpsi : psi ≠ 1)
    [Fintype (Residue (ZMod 3) (∏ P ∈ T, P))ˣ] :
    let hG : (∏ P ∈ T, P).Monic := monic_prod_of_monic _ _ fun P hP => (hT P hP).1
    (∑ u : (Residue (ZMod 3) (∏ P ∈ T, P))ˣ, psi (residueCoeff (∏ P ∈ T, P) F hG u.val)) =
      ∏ P ∈ T, if P ∣ F then ((3 : ℂ) ^ P.natDegree - 1) else -1 := by
  intro hG
  let I := ↥T
  let P : I → Poly (ZMod 3) := Subtype.val
  have hPeq : (∏ i : I, P i) = ∏ Q ∈ T, Q := Finset.prod_attach T id
  let Q : I → Poly (ZMod 3) := fun i => ∏ j ∈ Finset.univ.erase i, P j
  have hm : ∀ i : I, (P i).Monic := fun i => (hT i.val i.property).1
  have hp : ∀ i : I, Irreducible (P i) := fun i => (hT i.val i.property).2
  have hpos : ∀ i : I, 0 < (P i).natDegree := fun i => irreducible_natDegree_pos (hp i)
  have hQ : ∀ i : I, (Q i).Monic := fun i => monic_prod_of_monic _ _ fun j _ => hm j
  have hf : ∀ i : I, (∏ j : I, P j) = P i * Q i := fun i =>
    (Finset.mul_prod_erase Finset.univ P (Finset.mem_univ i)).symm
  have hcross : ∀ i j : I, i ≠ j → P i ∣ Q j := fun i j hij =>
    Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  have hcop : ∀ i : I, IsCoprime (P i) (Q i) := by
    intro i
    refine IsCoprime.prod_right fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    by_contra hc
    have hd := (Irreducible.dvd_iff_not_isCoprime (hp i)).mpr hc
    exact hij (Subtype.val_injective (eq_of_monic_of_associated (hm i) (hm j)
      ((hp i).associated_of_dvd (hp j) hd)))
  choose a c hac using hcop
  have hc : ∀ i : I, P i ∣ 1 - c i * Q i := by
    intro i
    refine ⟨a i, ?_⟩
    linear_combination -(hac i)
  haveI : ∀ i : I, Nontrivial ((ZMod 3)[X] ⧸ Ideal.span ({P i} : Set (ZMod 3)[X])) := by
    intro i
    letI : Fact (Irreducible (P i)) := ⟨hp i⟩
    letI : Field ((ZMod 3)[X] ⧸ Ideal.span ({P i} : Set (ZMod 3)[X])) :=
      (inferInstance : Field (AdjoinRoot (P i)))
    infer_instance
  have hu : ∀ i : I, ∀ x : (ZMod 3)[X] ⧸ Ideal.span ({P i} : Set (ZMod 3)[X]),
      x ≠ 0 → IsUnit x := by
    intro i x hx
    letI : Fact (Irreducible (P i)) := ⟨hp i⟩
    letI : Field ((ZMod 3)[X] ⧸ Ideal.span ({P i} : Set (ZMod 3)[X])) :=
      (inferInstance : Field (AdjoinRoot (P i)))
    exact isUnit_iff_ne_zero.mpr hx
  letI : ∀ i : I, Fintype ((ZMod 3)[X] ⧸ Ideal.span ({P i} : Set (ZMod 3)[X])) :=
    fun i => HayesCharacterEstimates.residueFintype (P i) (hm i).ne_zero
  letI : ∀ i : I, Fintype ((ZMod 3)[X] ⧸ Ideal.span ({P i} : Set (ZMod 3)[X]))ˣ :=
    fun i => Fintype.ofFinite _
  letI : Fintype ((ZMod 3)[X] ⧸ Ideal.span ({∏ j : I, P j} : Set (ZMod 3)[X])) :=
    HayesCharacterEstimates.residueFintype (∏ j : I, P j) (monic_prod_of_monic _ _ fun j _ => hm j).ne_zero
  let ft0 : Fintype ((ZMod 3)[X] ⧸ Ideal.span ({∏ j : I, P j} : Set (ZMod 3)[X]))ˣ :=
    Fintype.ofFinite _
  letI := ft0
  have hsr := squarefree_ramanujan_product P Q c Subtype.val_injective hm hp hpos hQ hf hcross hc
    F psi hpsi hu
  have hcard : ∀ i : I,
      (Fintype.card ((ZMod 3)[X] ⧸ Ideal.span ({P i} : Set (ZMod 3)[X])) : ℂ) =
        (3 : ℂ) ^ (P i).natDegree := by
    intro i
    have h1 : Nat.card ((ZMod 3)[X] ⧸ Ideal.span ({P i} : Set (ZMod 3)[X])) =
        3 ^ (P i).natDegree := by
      change Nat.card (AdjoinRoot (P i)) = 3 ^ (P i).natDegree
      simpa only [ZMod.card] using HayesCharacterEstimates.residue_card (P i) (hm i).ne_zero
    rw [Nat.card_eq_fintype_card] at h1
    exact_mod_cast h1
  simp_rw [hcard] at hsr
  have hprod_eq :
      (∏ i : I, if P i ∣ F then ((3 : ℂ) ^ (P i).natDegree - 1) else -1) =
        ∏ R ∈ T, if R ∣ F then ((3 : ℂ) ^ R.natDegree - 1) else -1 :=
    Finset.prod_attach T (fun R => if R ∣ F then ((3 : ℂ) ^ R.natDegree - 1) else -1)
  rw [hprod_eq] at hsr
  have htransport : ∀ (G : Poly (ZMod 3)) (hG' : G.Monic) [ft : Fintype (Residue (ZMod 3) G)ˣ],
      (∏ j : I, P j) = G →
      (∑ u : (Residue (ZMod 3) G)ˣ, psi (residueCoeff G F hG' u.val)) =
        ∏ R ∈ T, if R ∣ F then ((3 : ℂ) ^ R.natDegree - 1) else -1 := by
    intro G hG' ft hEq
    subst hEq
    have hft : ft = ft0 := Subsingleton.elim ft ft0
    subst hft
    exact hsr
  exact htransport (∏ R ∈ T, R) hG hPeq

/-- Nonsquarefree Ramanujan sum vanishes whenever the numerator is coprime to the modulus. -/
theorem adjacent_nonsquarefree_ramanujan_zero {G A : Poly (ZMod 3)}
    (hG : G.Monic) (hnsq : ¬ Squarefree G) (hcop : IsCoprime A G)
    (psi : AddChar (ZMod 3) ℂ) (hpsi : psi ≠ 1)
    [Fintype (Residue (ZMod 3) G)ˣ] :
    (∑ u : (Residue (ZMod 3) G)ˣ, psi (residueCoeff G A hG u.val)) = 0 := by
  have hnd : ¬ (normalizedFactors G).Nodup := by
    rwa [← squarefree_iff_nodup_normalizedFactors hG.ne_zero]
  rw [Multiset.nodup_iff_count_le_one] at hnd
  push Not at hnd
  obtain ⟨P, hPcnt⟩ := hnd
  have hPmem : P ∈ normalizedFactors G := Multiset.count_pos.mp (by omega)
  obtain ⟨hPi, hPm, _⟩ := (Polynomial.mem_normalizedFactors_iff hG.ne_zero).mp hPmem
  have hle : (P ::ₘ P ::ₘ 0 : Multiset (Poly (ZMod 3))) ≤ normalizedFactors G := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x = P
    · subst hx
      simp only [Multiset.count_cons_self, Multiset.count_zero]
      omega
    · simp [hx]
  have hprod_eq : (normalizedFactors G).prod = G := by
    simpa [hG.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors G
  have hdvd : P * P ∣ G := by
    have hpp : (P ::ₘ P ::ₘ 0 : Multiset (Poly (ZMod 3))).prod = P * P := by simp
    rw [← hprod_eq, ← hpp]
    exact Multiset.prod_dvd_prod_of_le hle
  obtain ⟨R, hR⟩ := hdvd
  let Q := P * R
  have hGeq : G = P * Q := by rw [hR, mul_assoc]
  have hQm : Q.Monic := hPm.of_mul_monic_left (hGeq ▸ hG)
  have hPQ : P ∣ Q := ⟨R, rfl⟩
  have hpos : 0 < P.natDegree := irreducible_natDegree_pos hPi
  have hPA : ¬ P ∣ A := by
    intro hd
    obtain ⟨u, v, huv⟩ := hcop
    have hu : P ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_right (hGeq ▸ dvd_mul_right P Q) v)
    exact hPi.not_isUnit (isUnit_of_dvd_one hu)
  have htransport : ∀ (H : Poly (ZMod 3)) (hH : H.Monic) [ft : Fintype (Residue (ZMod 3) H)ˣ],
      P * Q = H →
      (∑ u : (Residue (ZMod 3) H)ˣ, psi (residueCoeff H A hH u.val)) = 0 := by
    intro H hH ft hEq
    subst hEq
    exact ramanujan_zero_of_repeated_factor P Q A hPm hQm hpos hPQ hPA psi hpsi
  exact htransport G hG hGeq.symm

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_totient_prod_monic_irred
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_squarefree_ramanujan_sum
#print axioms AdjacentDegreeExceptionalSet.Exceptional.adjacent_nonsquarefree_ramanujan_zero
