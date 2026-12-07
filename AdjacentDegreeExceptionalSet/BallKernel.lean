/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open Polynomial
open scoped BigOperators

namespace AdjacentDegreeExceptionalSet.Exceptional

variable {K : Type*} [Field K]

noncomputable def approximationMap (B : ℕ) (S : K[X]) :
    (Fin (B+1) → K) →ₗ[K] (Fin B → K) where
  toFun g i := ∑ j, g j * S.coeff (1+i.val+j.val)
  map_add' g h := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    ext i
    simp [mul_assoc, Finset.mul_sum]

theorem approximation_kernel (B : ℕ) (S : K[X]) :
    ∃ g : Fin (B+1) → K, g ≠ 0 ∧ approximationMap B S g = 0 := by
  classical
  by_contra h
  have hi : Function.Injective (approximationMap B S) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro g hg
    change g = 0
    by_contra hn
    exact h ⟨g, hn, hg⟩
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  simp at hr

/-- A finite jet belongs to a ball when its cross-multiplied residual
vanishes through degree B+d. -/
def inApproximationBall (B d : ℕ) (S U V : K[X]) : Prop :=
  X ^ (B+d+1) ∣ V*S-U

theorem ball_cross_unique {B d e : ℕ} {S U V U' V' : K[X]}
    (hd : d ≤ B) (he : e ≤ B)
    (hu : U.natDegree ≤ d) (hv : V.natDegree ≤ d)
    (hu' : U'.natDegree ≤ e) (hv' : V'.natDegree ≤ e)
    (ha : inApproximationBall B d S U V)
    (hb : inApproximationBall B e S U' V') :
    U * V' = U' * V := by
  have ha' : (X : K[X]) ^ (d+e+1) ∣ V*S-U :=
    (pow_dvd_pow _ (by omega)).trans ha
  have hb' : (X : K[X]) ^ (d+e+1) ∣ V'*S-U' :=
    (pow_dvd_pow _ (by omega)).trans hb
  have hdiv : (X : K[X]) ^ (d+e+1) ∣ U*V'-U'*V := by
    have h := (hb'.mul_left V).sub (ha'.mul_left V')
    convert h using 1 <;> ring
  have hdeg : (U*V'-U'*V).natDegree ≤ d+e := by
    refine (natDegree_sub_le_of_le ?_ ?_).trans (max_self (d+e)).le
    · exact natDegree_mul_le_of_le hu hv'
    · rw [Nat.add_comm d e]
      exact natDegree_mul_le_of_le hu' hv
  apply sub_eq_zero.mp
  by_contra hn
  have hh := natDegree_le_of_dvd hdiv hn
  rw [natDegree_X_pow] at hh
  omega

theorem raw_ball_exists (B : ℕ) (S : K[X]) (hS : S.coeff 0 = 0) :
    ∃ U V : K[X], V ≠ 0 ∧ U.coeff 0 = 0 ∧ U.natDegree ≤ B ∧
      V.natDegree ≤ B ∧ inApproximationBall B B S U V := by
  classical
  obtain ⟨g, hg, hker⟩ := approximation_kernel B S
  let V := ∑ j : Fin (B+1), monomial (B-j.val) (g j)
  have hvdeg : V.natDegree ≤ B := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (Nat.sub_le _ _)
  have hvcoeff (j : Fin (B+1)) : V.coeff (B-j.val) = g j := by
    unfold V
    rw [finsetSum_coeff]
    refine (Finset.sum_eq_single j ?_ ?_).trans (by simp)
    · intro i hi hij
      rw [coeff_monomial, ite_eq_right]
      intro he
      apply hij
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      omega
    · simp
  have hv : V ≠ 0 := by
    intro h
    apply hg
    funext j
    rw [← hvcoeff, h]
    simp
  let U := Polynomial.ofFn (B+1) (fun i => (V*S).coeff i.val)
  refine ⟨U, V, hv, ?_, ?_, hvdeg, ?_⟩
  · dsimp [U]
    rw [ofFn_coeff_eq_val_of_lt _ (by omega), mul_coeff_zero, hS, mul_zero]
  · exact Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _)
  · apply X_pow_dvd_iff.mpr
    intro n hn
    rw [coeff_sub]
    by_cases h : n < B+1
    · rw [ofFn_coeff_eq_val_of_lt _ h, sub_self]
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), sub_zero]
      let i : Fin B := ⟨n-(B+1), by omega⟩
      have hi : approximationMap B S g i = 0 := congrFun hker i
      unfold V
      rw [Finset.sum_mul, finsetSum_coeff]
      convert hi using 1
      apply Finset.sum_congr rfl
      intro j hj
      have hn' : n = (1+i.val+j.val)+(B-j.val) := by
        have := j.isLt
        dsimp [i]
        omega
      nth_rw 1 [hn']
      rw [coeff_monomial_mul]

theorem reduced_ball_exists (B : ℕ) (S : K[X]) (hS : S.coeff 0 = 0) :
    ∃ (d : ℕ) (U V : K[X]), d ≤ B ∧ V.coeff 0 ≠ 0 ∧ U.coeff 0 = 0 ∧
      U.natDegree ≤ d ∧ V.natDegree ≤ d ∧ IsCoprime U V ∧
      inApproximationBall B d S U V := by
  classical
  obtain ⟨U,V,hV,_,hdU,hdV,hball⟩ := raw_ball_exists B S hS
  let g := EuclideanDomain.gcd U V
  obtain ⟨u,hu⟩ : g ∣ U := EuclideanDomain.gcd_dvd_left U V
  obtain ⟨v,hv⟩ : g ∣ V := EuclideanDomain.gcd_dvd_right U V
  have hg : g ≠ 0 := by
    intro h
    exact hV (by simp [hv,h])
  have hv0 : v ≠ 0 := by
    intro h
    exact hV (by simp [hv,h])
  have hc : IsCoprime u v := by
    refine ⟨EuclideanDomain.gcdA U V, EuclideanDomain.gcdB U V, ?_⟩
    apply mul_left_cancel₀ hg
    calc
      g * (_ * u + _ * v) =
          U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V := by
            rw [hu,hv]
            ring
      _ = g * 1 := by
        rw [mul_one]
        exact (EuclideanDomain.gcd_eq_gcd_ab U V).symm
  have hgd : g.natDegree ≤ B := (natDegree_le_of_dvd ⟨v,hv⟩ hV).trans hdV
  let d := B-g.natDegree
  have hud : u.natDegree ≤ d := by
    by_cases h : u = 0
    · simp [h]
    · rw [hu, natDegree_mul hg h] at hdU
      dsimp [d]
      omega
  have hvd : v.natDegree ≤ d := by
    rw [hv, natDegree_mul hg hv0] at hdV
    dsimp [d]
    omega
  have hnew : inApproximationBall B d S u v := by
    change (X : K[X]) ^ (B+d+1) ∣ v*S-u
    by_cases hz : v*S-u = 0
    · simp [hz]
    have hold : (X : K[X])^(B+B+1) ∣ g*(v*S-u) := by
      change (X : K[X])^(B+B+1) ∣ V*S-U at hball
      rw [hu,hv] at hball
      simpa [mul_sub,mul_assoc] using hball
    have htrail := le_natTrailingDegree (mul_ne_zero hg hz) (X_pow_dvd_iff.mp hold)
    rw [natTrailingDegree_mul hg hz] at htrail
    have hbound := natTrailingDegree_le_natDegree g
    apply X_pow_dvd_iff.mpr
    intro j hj
    apply coeff_eq_zero_of_lt_natTrailingDegree
    dsimp [d] at hj
    omega
  have hu0 : u.coeff 0 = 0 := by
    have h := (X_pow_dvd_iff.mp hnew) 0 (by omega)
    simpa [coeff_sub, mul_coeff_zero, hS] using h
  have hvC : v.coeff 0 ≠ 0 := by
    intro h
    obtain ⟨a,b,hab⟩ := hc
    have hh := congrArg (fun f : K[X] => f.coeff 0) hab
    simp [mul_coeff_zero, hu0, h] at hh
  exact ⟨d,u,v,Nat.sub_le _ _,hvC,hu0,hud,hvd,hc,hnew⟩

def BallCenter (B : ℕ) (S U V : K[X]) : Prop :=
  let d := max U.natDegree V.natDegree
  d ≤ B ∧ V.coeff 0 = 1 ∧ U.coeff 0 = 0 ∧ IsCoprime U V ∧
    inApproximationBall B d S U V

theorem ball_partition (B : ℕ) (S : K[X]) (hS : S.coeff 0 = 0) :
    ∃! center : K[X] × K[X], BallCenter B S center.1 center.2 := by
  obtain ⟨d,u,v,hd,hv,hu,hud,hvd,hc,ha⟩ := reduced_ball_exists B S hS
  let c := C (v.coeff 0)⁻¹
  have hcu : IsUnit (v.coeff 0)⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero hv)
  let u' := c*u
  let v' := c*v
  have hdu : u'.natDegree ≤ d := (natDegree_C_mul_of_isUnit hcu u).le.trans hud
  have hdv : v'.natDegree ≤ d := (natDegree_C_mul_of_isUnit hcu v).le.trans hvd
  have hv' : v'.coeff 0 = 1 := by simp [v',c,hv]
  have hu' : u'.coeff 0 = 0 := by simp [u',c,hu]
  have hc' : IsCoprime u' v' := by
    obtain ⟨a,b,hab⟩ := hc
    refine ⟨C (v.coeff 0)*a,C (v.coeff 0)*b,?_⟩
    have hinv : C (v.coeff 0) * c = 1 := by
      rw [← C_mul]
      simp [hv]
    calc
      _ = (C (v.coeff 0)*c)*(a*u+b*v) := by dsimp [u',v']; ring
      _ = 1 := by rw [hinv,hab,mul_one]
  have ha' : inApproximationBall B (max u'.natDegree v'.natDegree) S u' v' := by
    change (X : K[X])^(B+max u'.natDegree v'.natDegree+1) ∣ v'*S-u'
    have hpow : (X : K[X])^(B+max u'.natDegree v'.natDegree+1) ∣ X^(B+d+1) :=
      pow_dvd_pow _ (by have := max_le hdu hdv; omega)
    have h := hpow.trans ha
    have hh := h.mul_left c
    simpa [u',v',mul_sub,mul_assoc] using hh
  refine ⟨(u',v'),⟨(max_le hdu hdv).trans hd,hv',hu',hc',ha'⟩,?_⟩
  rintro ⟨U,V⟩ ⟨hD,hV,_,hUV,hB⟩
  have hcross := ball_cross_unique hD ((max_le hdu hdv).trans hd)
    (le_max_left U.natDegree V.natDegree) (le_max_right U.natDegree V.natDegree)
    (le_max_left u'.natDegree v'.natDegree) (le_max_right u'.natDegree v'.natDegree) hB ha'
  have hV0 : V ≠ 0 := by intro h; simp [h] at hV
  have hv0 : v' ≠ 0 := by intro h; simp [h] at hv'
  obtain ⟨q,hq⟩ : V ∣ v' := hUV.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left V u')
  have hback : v' ∣ V := hc'.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left v' U)
  have hdq := natDegree_le_of_dvd hback hV0
  have hq0 : q ≠ 0 := by intro h; exact hv0 (by simp [hq,h])
  rw [hq, natDegree_mul hV0 hq0] at hdq
  have hqC := eq_C_of_natDegree_le_zero (show q.natDegree ≤ 0 by omega)
  have hq1 : q.coeff 0 = 1 := by
    have h := congrArg (fun f : K[X] => f.coeff 0) hq
    simpa [hv',hV,mul_coeff_zero] using h.symm
  rw [hqC,hq1,C_1,mul_one] at hq
  apply Prod.ext
  · apply mul_right_cancel₀ hV0
    simpa [hq] using hcross
  · exact hq.symm

end AdjacentDegreeExceptionalSet.Exceptional

#print axioms AdjacentDegreeExceptionalSet.Exceptional.approximation_kernel

#print axioms AdjacentDegreeExceptionalSet.Exceptional.ball_cross_unique

#print axioms AdjacentDegreeExceptionalSet.Exceptional.raw_ball_exists

#print axioms AdjacentDegreeExceptionalSet.Exceptional.reduced_ball_exists

#print axioms AdjacentDegreeExceptionalSet.Exceptional.ball_partition
