/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import AdjacentDegreeExceptionalSet.Core.PrincipalEuler
public import AdjacentDegreeExceptionalSet.Core.CrtSplit
public import AdjacentDegreeExceptionalSet.SingularTail

@[expose] public section

open scoped BigOperators
open Polynomial UniqueFactorizationMonoid
open AdjacentDegreeExceptionalSet AdjacentDegreeExceptionalSet.ArithmeticEuler

namespace AdjacentDegreeExceptionalSet.Exceptional

noncomputable section
open Classical

set_option maxHeartbeats 1200000

local notation "K" => ZMod 3

def totientBudgetSmallPrimes (d : ℕ) : Finset (Poly K) :=
  (Finset.Icc 1 d).biUnion (primes K)

def totientBudgetLocalWeight (P : Poly K) : ℝ :=
  ((3 : ℝ) ^ P.natDegree - 1)⁻¹

private theorem primeWeight_nonneg (P : Poly K) : 0 ≤ totientBudgetLocalWeight P := by
  unfold totientBudgetLocalWeight
  exact inv_nonneg.mpr (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

private theorem geometric_budget (d : ℕ) :
    (∑ j ∈ Finset.range d, (3 : ℝ) / 2 / 3 ^ (j + 1)) =
      (3 / 4 : ℝ) * (1 - (3 : ℝ)⁻¹ ^ d) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (3 : ℝ) d, pow_succ ((3 : ℝ)⁻¹) d]
    rw [inv_pow]
    field_simp
    <;> ring

theorem smallPrimes_reciprocal_budget (d : ℕ) :
    (∑ P ∈ totientBudgetSmallPrimes d, totientBudgetLocalWeight P / (3 : ℝ) ^ P.natDegree) ≤ 3 / 4 := by
  unfold totientBudgetSmallPrimes
  rw [Finset.sum_biUnion]
  · calc
      _ ≤ ∑ j ∈ Finset.Icc 1 d, (3 : ℝ) / 2 / 3 ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := (Finset.mem_Icc.mp hj).1
        have hx : (3 : ℝ) ≤ 3 ^ j := by
          simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hj')
        have hp : (0 : ℝ) < 3 ^ j := by positivity
        have hc : ((primes K j).card : ℝ) ≤ 3 ^ j := by
          exact_mod_cast (show (primes K j).card ≤ 3 ^ j from
            (Finset.card_filter_le _ _).trans (by rw [monics_card, ZMod.card]))
        calc
          _ = ((primes K j).card : ℝ) * ((3 ^ j - 1)⁻¹ / (3 : ℝ) ^ j) := by
            calc
              _ = ∑ _P ∈ primes K j, ((3 ^ j - 1)⁻¹ / (3 : ℝ) ^ j) := by
                apply Finset.sum_congr rfl
                intro P hP
                simp [totientBudgetLocalWeight, (mem_primes_iff.mp hP).2.1]
              _ = _ := by simp [nsmul_eq_mul]
          _ ≤ 3 ^ j * ((3 ^ j - 1)⁻¹ / (3 : ℝ) ^ j) := by
            apply mul_le_mul_of_nonneg_right hc
            exact div_nonneg (inv_nonneg.mpr (by linarith)) hp.le
          _ = ((3 : ℝ) ^ j - 1)⁻¹ := by field_simp
          _ ≤ _ := by
            rw [inv_eq_one_div]
            exact (div_le_div_iff₀ (by linarith) hp).mpr (by linarith)
      _ = ∑ j ∈ Finset.range d, (3 : ℝ) / 2 / 3 ^ (j + 1) := by
        symm
        apply Finset.sum_bij (fun j _ => j + 1)
        · intro j hj
          have := Finset.mem_range.mp hj
          exact Finset.mem_Icc.mpr (by omega)
        · intro a ha b hb hab
          omega
        · intro j hj
          have := Finset.mem_Icc.mp hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intros
          rfl
      _ ≤ _ := by rw [geometric_budget]; nlinarith [show 0 ≤ ((3 : ℝ)⁻¹)^d by positivity]
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro P hPi hPj
    exact hij ((mem_primes_iff.mp hPi).2.1.symm.trans (mem_primes_iff.mp hPj).2.1)

theorem smallPrimes_euler_lt_three (d : ℕ) :
    (∏ P ∈ totientBudgetSmallPrimes d, (1 + totientBudgetLocalWeight P / (3 : ℝ) ^ P.natDegree)) < 3 := by
  refine (AdjacentDegreeExceptionalSet.EulerProduct.tiltedEulerBound _ _ (3 / 4)
    (fun P _ => div_nonneg (primeWeight_nonneg P) (by positivity))
    (smallPrimes_reciprocal_budget d)).trans_lt ?_
  exact (Real.exp_le_exp.mpr (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_lt
    (Real.exp_one_lt_d9.trans (by norm_num))

def totientBudgetFactorSet (G : Poly K) : Finset (Poly K) :=
  (normalizedFactors G).toFinset

def totientBudgetWeight (G : Poly K) : ℝ :=
  ∏ P ∈ totientBudgetFactorSet G, totientBudgetLocalWeight P

private theorem factorSet_subset (d : ℕ) {G : Poly K} (hG : G ∈ monics K d) :
    totientBudgetFactorSet G ⊆ totientBudgetSmallPrimes d := by
  intro P hP
  obtain ⟨hm, hd⟩ := mem_monics_iff.mp hG
  obtain ⟨hi, hp, hv⟩ :=
    (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hP)
  exact Finset.mem_biUnion.mpr ⟨P.natDegree,
    Finset.mem_Icc.mpr ⟨irreducible_natDegree_pos hi, hd ▸ natDegree_le_of_dvd hv hm.ne_zero⟩,
    mem_primes_iff.mpr ⟨hp, rfl, hi⟩⟩

private theorem degree_product {T : Finset (Poly K)} (hm : ∀ P ∈ T, Monic P) :
    (∏ P ∈ T, P).natDegree = ∑ P ∈ T, P.natDegree := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P T hP ih =>
    have hmT : ∀ Q ∈ T, Monic Q := fun Q hQ => hm Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hP, Finset.sum_insert hP,
      (hm P (Finset.mem_insert_self _ _)).natDegree_mul (monic_prod_of_monic _ _ hmT), ih hmT]

private theorem factor_degree_finset {G : Poly K} (hm : G.Monic) (hs : Squarefree G) :
    (∑ P ∈ totientBudgetFactorSet G, P.natDegree) = G.natDegree := by
  have hn : (normalizedFactors G).Nodup := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have hprod : (∏ P ∈ totientBudgetFactorSet G, P) = G := by
    unfold Finset.prod
    change ((totientBudgetFactorSet G).val.map id).prod = G
    rw [Multiset.map_id, totientBudgetFactorSet, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
    simpa [hm.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors G
  have hmonic (P : Poly K) (hP : P ∈ totientBudgetFactorSet G) : P.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1
  rw [← degree_product hmonic, hprod]

private theorem norm_mul_weight {G : Poly K} (hm : G.Monic) (hs : Squarefree G) :
    (3 : ℝ)^G.natDegree * totientBudgetWeight G =
      ∑ T ∈ (totientBudgetFactorSet G).powerset, ∏ P ∈ T, totientBudgetLocalWeight P := by
  rw [← Finset.prod_one_add, ← factor_degree_finset hm hs,
    ← Finset.prod_pow_eq_pow_sum, totientBudgetWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P hP
  have hi := irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp hP)
  have hx : (3 : ℝ) ≤ 3 ^ P.natDegree := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (irreducible_natDegree_pos hi))
  have hne : (3 : ℝ) ^ P.natDegree - 1 ≠ 0 := by linarith
  unfold totientBudgetLocalWeight
  field_simp
  ring

private theorem subset_product_dvd {G : Poly K} (hm : G.Monic) (hs : Squarefree G)
    {T : Finset (Poly K)} (hT : T ⊆ totientBudgetFactorSet G) : (∏ P ∈ T, P) ∣ G := by
  have hn : (normalizedFactors G).Nodup := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have he : (∏ P ∈ totientBudgetFactorSet G, P) = G := by
    unfold Finset.prod
    change ((totientBudgetFactorSet G).val.map id).prod = G
    rw [Multiset.map_id, totientBudgetFactorSet, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
    simpa [hm.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors G
  rw [← he]
  exact Finset.prod_dvd_prod_of_subset T (totientBudgetFactorSet G) id hT

private theorem divisor_fiber_card (d : ℕ) (H : Poly K) (hm : H.Monic) :
    ((monics K d).filter (H ∣ ·)).card ≤ 3 ^ (d - H.natDegree) := by
  trans (monics K (d - H.natDegree)).card
  · apply Finset.card_le_card_of_injOn (fun G => G /ₘ H)
    · intro G hG
      obtain ⟨hg, hd⟩ := mem_monics_iff.mp (Finset.mem_filter.mp hG).1
      obtain ⟨Q, hQ⟩ := (Finset.mem_filter.mp hG).2
      have hq : Q.Monic := hm.of_mul_monic_left (hQ ▸ hg)
      have hdiv : G /ₘ H = Q := by
        rw [hQ]
        exact (div_modByMonic_unique Q 0 hm ⟨by simp [mul_comm], by rw [degree_eq_natDegree hm.ne_zero]; simp⟩).1
      change G /ₘ H ∈ monics K (d - H.natDegree)
      rw [hdiv]
      exact mem_monics_iff.mpr ⟨hq, by rw [hQ, hm.natDegree_mul hq] at hd; omega⟩
    · intro G hG F hF he
      have hmul (A : Poly K) (ha : H ∣ A) : A /ₘ H * H = A := by
        obtain ⟨Q, rfl⟩ := ha
        have hquot : (H * Q) /ₘ H = Q :=
          (div_modByMonic_unique Q 0 hm ⟨by simp [mul_comm], by rw [degree_eq_natDegree hm.ne_zero]; simp⟩).1
        rw [hquot, mul_comm]
      change G /ₘ H = F /ₘ H at he
      rw [← hmul G (Finset.mem_filter.mp hG).2, he, hmul F (Finset.mem_filter.mp hF).2]
  · simp only [monics_card, ZMod.card, le_refl]


theorem sqfree_totient_product_sum_lt_three (d : ℕ) :
    (∑ G ∈ (monics K d).filter Squarefree, totientBudgetWeight G) < 3 := by
  let gs := (monics K d).filter Squarefree
  let ts := (totientBudgetSmallPrimes d).powerset
  let wt (T : Finset (Poly K)) := ∏ P ∈ T, totientBudgetLocalWeight P
  let deg (T : Finset (Poly K)) := ∑ P ∈ T, P.natDegree
  have hwt (T : Finset (Poly K)) : 0 ≤ wt T :=
    Finset.prod_nonneg fun P _ => primeWeight_nonneg P
  have hgs (G : Poly K) (hG : G ∈ gs) : G.Monic ∧ G.natDegree = d ∧ Squarefree G := by
    have hs := Finset.mem_filter.mp hG
    exact ⟨(mem_monics_iff.mp hs.1).1, (mem_monics_iff.mp hs.1).2, hs.2⟩
  have hnorm :
      (3 : ℝ)^d * (∑ G ∈ gs, totientBudgetWeight G) =
        ∑ G ∈ gs, ∑ T ∈ ts, if T ⊆ totientBudgetFactorSet G then wt T else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G hG
    rw [← (hgs G hG).2.1, norm_mul_weight (hgs G hG).1 (hgs G hG).2.2, ← Finset.sum_filter]
    congr 1
    ext T
    simp only [ts, Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun ht => ⟨ht.trans (factorSet_subset d (Finset.mem_filter.mp hG).1), ht⟩,
      And.right⟩
  have hfiber (T : Finset (Poly K)) (hT : T ∈ ts) :
      (((gs.filter (fun G => T ⊆ totientBudgetFactorSet G)).card : ℕ) : ℝ) * wt T ≤
        (3 : ℝ)^d * (wt T / (3 : ℝ)^deg T) := by
    by_cases hempty : (gs.filter (fun G => T ⊆ totientBudgetFactorSet G)).Nonempty
    · obtain ⟨G, hG⟩ := hempty
      let H : Poly K := ∏ P ∈ T, P
      have hmT (P : Poly K) (hP : P ∈ T) : P.Monic := by
        have hp := (Finset.mem_powerset.mp hT) hP
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
        exact (mem_primes_iff.mp hj).1
      have hm : H.Monic := monic_prod_of_monic _ _ hmT
      have hdeg : H.natDegree = deg T := degree_product hmT
      have hsub : gs.filter (fun G => T ⊆ totientBudgetFactorSet G) ⊆
          (monics K d).filter (H ∣ ·) := by
        intro A hA
        have ha := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha.1).1,
          subset_product_dvd (hgs A ha.1).1 (hgs A ha.1).2.2 ha.2⟩
      have hle : deg T ≤ d := by
        rw [← hdeg, ← (hgs G (Finset.mem_filter.mp hG).1).2.1]
        exact natDegree_le_of_dvd (Finset.mem_filter.mp (hsub hG)).2
          (hgs G (Finset.mem_filter.mp hG).1).1.ne_zero
      have hcount : ((gs.filter (fun G => T ⊆ totientBudgetFactorSet G)).card : ℝ) ≤ 3 ^ (d - deg T) := by
        exact_mod_cast ((Finset.card_le_card hsub).trans (hdeg ▸ divisor_fiber_card d H hm))
      calc
        _ ≤ (3 : ℝ)^(d - deg T) * wt T := mul_le_mul_of_nonneg_right hcount (hwt T)
        _ = _ := by
          have he : (3 : ℝ)^d = (3 : ℝ)^(d - deg T) * 3 ^ deg T := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          rw [he]
          field_simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg (hwt T) (by positivity))
  have hb : (∑ G ∈ gs, totientBudgetWeight G) ≤
      ∑ T ∈ ts, wt T / (3 : ℝ)^deg T := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℝ)^d)
    rw [hnorm, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T hT
    rw [← Finset.sum_filter]
    simpa [nsmul_eq_mul] using hfiber T hT
  have he : (∑ T ∈ ts, wt T / (3 : ℝ)^deg T) =
      ∏ P ∈ totientBudgetSmallPrimes d, (1 + totientBudgetLocalWeight P / (3 : ℝ)^P.natDegree) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  exact (hb.trans_eq he).trans_lt (smallPrimes_euler_lt_three d)


theorem sqfree_totient_sum_lt_three (d : ℕ) :
    (∑ G ∈ (monics K d).filter Squarefree,
      (Nat.card (AdjoinRoot G)ˣ : ℝ)⁻¹) < 3 := by
  refine (lt_of_eq_of_lt ?_ (sqfree_totient_product_sum_lt_three d))
  apply Finset.sum_congr rfl
  intro G hG
  have hm := (mem_monics_iff.mp (Finset.mem_filter.mp hG).1).1
  have hs := (Finset.mem_filter.mp hG).2
  have hn : (normalizedFactors G).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have hexp (i : HayesCharacterEstimates.factorIndices G) : HayesCharacterEstimates.factorExp G i = 1 := by
    have hi : HayesCharacterEstimates.factorPoly G i ∈ normalizedFactors G :=
      Multiset.mem_toFinset.mp i.property
    exact (Multiset.nodup_iff_count_le_one.mp hn _).antisymm (Multiset.count_pos.mpr hi)
  have hc : Nat.card (AdjoinRoot G)ˣ =
      ∏ P ∈ totientBudgetFactorSet G, (3 ^ P.natDegree - 1) := by
    have h := HayesCharacterEstimates.polynomial_crt_unit_split_count_explicit G 0 hm.ne_zero
    have hleft : Nat.card {u : (AdjoinRoot G)ˣ //
        IsUnit (AdjoinRoot.mk G 0 - (u : AdjoinRoot G))} =
        Nat.card (AdjoinRoot G)ˣ := by
      apply Nat.card_congr
      refine
        { toFun := Subtype.val
          invFun := fun u => ⟨u, ?_⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simpa using u.isUnit.neg
    rw [hleft] at h
    rw [h]
    simp only [hexp, Nat.sub_self, mul_zero, pow_zero, one_mul, map_zero, ite_true, ZMod.card]
    change (∏ i ∈ (totientBudgetFactorSet G).attach, (3 ^ i.val.natDegree - 1)) = _
    exact Finset.prod_attach (totientBudgetFactorSet G) (fun P => 3 ^ P.natDegree - 1)
  rw [hc, Nat.cast_prod, ← Finset.prod_inv_distrib, totientBudgetWeight]
  apply Finset.prod_congr rfl
  intro P _
  unfold totientBudgetLocalWeight
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow, Nat.cast_one,
    show ((3 : ℕ) : ℝ) = 3 by norm_num]

end
end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.sqfree_totient_sum_lt_three
