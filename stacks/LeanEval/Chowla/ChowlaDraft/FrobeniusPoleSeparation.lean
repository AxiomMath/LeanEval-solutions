module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Valuation separation of Frobenius terms

In Bombieri's auxiliary-function argument, distinct pole orders give disjoint valuation bands, so the Frobenius-twisted sum has a dominant term and cannot vanish (`frobenius_pole_separation`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators WithZero
open WithZero
variable {K : Type*} [Field K]

/-- A finite sum with pairwise different nonzero valuations cannot vanish. -/
theorem valuation_sum_ne_zero_of_distinct {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {ι : Type*} [Fintype ι] (g : ι → K)
    (hdist : ∀ i j, g i≠0 → g j≠0 → i≠j → v (g i)≠v (g j))
    (hne : ∃ i, g i≠0) : (∑ i, g i)≠0 := by
  classical
  let s := Finset.univ.filter (fun i => g i≠0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun i => v (g i)) hs
  have hgj : g j≠0 := (Finset.mem_filter.mp hj).2
  have hval : v (∑ i, g i)=v (g j) := by
    apply v.map_sum_eq_of_lt (Finset.mem_univ j)
    intro i hi
    have hij : i≠j := by simpa using (Finset.mem_sdiff.mp hi).2
    by_cases hgi : g i=0
    · rw [hgi,map_zero]
      exact pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hgj)
    · exact lt_of_le_of_ne (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi⟩))
        (hdist i j hgi hgj hij)
  intro hz
  rw [hz,map_zero] at hval
  exact (map_ne_zero v).mpr hgj hval.symm

/-- Distinct integral pole orders produce disjoint Q-scaled valuation bands of width W< Q. -/
theorem valuation_frobenius_term_lt_of_pole_bands (v : Valuation K ℤᵐ⁰)
    {f g A B : K} {a b W : ℤ} {Q : ℕ}
    (hf : v f=exp a) (hg : v g=exp b) (hab : a< b)
    (hA : v A≤ exp W) (hB : 1≤ v B) (hW : W<(Q : ℤ)) :
    v (f^Q*A)< v (g^Q*B) := by
  rw [map_mul,map_mul,map_pow,map_pow,hf,hg]
  have hab' : a+1≤ b := by omega
  have hQ : (0 : ℤ)≤ Q := Int.natCast_nonneg Q
  have hscaled := mul_le_mul_of_nonneg_left hab' hQ
  calc
    exp a^Q*v A ≤ exp a^Q*exp W := mul_le_mul_of_nonneg_left hA zero_le
    _ = exp ((Q : ℤ)*a+W) := by rw [←exp_nsmul,←exp_add]; simp only [nsmul_eq_mul]
    _ < exp ((Q : ℤ)*b) := exp_lt_exp.mpr (by nlinarith)
    _ ≤ exp b^Q*v B := by
      rw [←exp_nsmul,nsmul_eq_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (show 0≤ exp ((Q : ℤ)*b) from zero_le)

/-- The valuation of the auxiliary sum is the valuation of a nonzero dominant term.
Integral pole orders may be negative; coefficients of zero are ignored. -/
theorem exists_dominant_frobenius_term (v : Valuation K ℤᵐ⁰)
    {ι : Type*} [Fintype ι] (f A : ι → K) (a : ι → ℤ)
    (ha : Function.Injective a) (hf : ∀ i, v (f i)=exp (a i))
    {W : ℤ} {Q : ℕ} (hW : W<(Q : ℤ))
    (hA : ∀ i, A i≠0 → 1≤ v (A i) ∧ v (A i)≤ exp W)
    (hne : ∃ i, A i≠0) :
    ∃ j, A j≠0 ∧ v (∑ i, f i^Q*A i)=v (f j^Q*A j) := by
  classical
  let s := Finset.univ.filter (fun i => A i≠0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s a hs
  have hAj : A j≠0 := (Finset.mem_filter.mp hj).2
  refine ⟨j,hAj,?_⟩
  apply v.map_sum_eq_of_lt (Finset.mem_univ j)
  intro i hi
  have hij : i≠j := by simpa using (Finset.mem_sdiff.mp hi).2
  by_cases hAi : A i=0
  · rw [hAi,mul_zero,map_zero,map_mul,map_pow,hf j]
    exact mul_pos (pow_pos exp_pos _) (lt_of_lt_of_le zero_lt_one (hA j hAj).1)
  · have hab : a i< a j := lt_of_le_of_ne
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hAi⟩)) (ha.ne hij)
    exact valuation_frobenius_term_lt_of_pole_bands v (hf i) (hf j) hab
      (hA i hAi).2 (hA j hAj).1 hW

/-- Bombieri's auxiliary sum does not vanish when its coefficient pole width is less than Q.
No Riemann–Roch or geometric estimate is assumed. -/
theorem frobenius_pole_separation (v : Valuation K ℤᵐ⁰)
    {ι : Type*} [Fintype ι] (f A : ι → K) (a : ι → ℤ)
    (ha : Function.Injective a) (hf : ∀ i, v (f i)=exp (a i))
    {W : ℤ} {Q : ℕ} (hW : W<(Q : ℤ))
    (hA : ∀ i, A i≠0 → 1≤ v (A i) ∧ v (A i)≤ exp W)
    (hne : ∃ i, A i≠0) : (∑ i, f i^Q*A i)≠0 := by
  obtain ⟨j,hAj,hval⟩ := exists_dominant_frobenius_term v f A a ha hf hW hA hne
  have hv : 0< v (f j^Q*A j) := by
    rw [map_mul,map_pow,hf j]
    exact mul_pos (pow_pos exp_pos _) (lt_of_lt_of_le zero_lt_one (hA j hAj).1)
  intro hz
  rw [hz,map_zero] at hval
  exact hv.ne' hval.symm

end ChowlaAndTwinPrimeOverFqT
