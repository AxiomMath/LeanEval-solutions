module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DivisorFactorization

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! The number of monic polynomial divisors has subexponential degree growth. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

/-- A linear factor is bounded by any fixed exponential, uniformly in its argument. -/
theorem exists_const_succ_le_pow {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, (m : ℝ) + 1 ≤ C * a ^ m := by
  let C : ℝ := 1 + (a - 1)⁻¹
  have hpos : 0 < a - 1 := sub_pos.mpr ha
  have hC : 1 ≤ C := le_add_of_nonneg_right (inv_nonneg.mpr hpos.le)
  have hCa : 1 ≤ C * (a - 1) := by
    dsimp [C]
    rw [add_mul, one_mul, inv_mul_cancel₀ hpos.ne']
    linarith
  refine ⟨C, hC, fun m ↦ ?_⟩
  have hb := one_add_mul_le_pow (a := a - 1) (by linarith : -2 ≤ a - 1) m
  have he : 1 + (a - 1) = a := by ring
  rw [he] at hb
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmul := mul_le_mul_of_nonneg_left hCa hm
  calc
    (m : ℝ) + 1 ≤ C * (1 + (m : ℝ) * (a - 1)) := by nlinarith
    _ ≤ C * a ^ m := mul_le_mul_of_nonneg_left hb (by linarith)

variable {F : Type*} [Field F] [Finite F]

/-- Every exponential of positive rate dominates the monic divisor count uniformly. -/
theorem card_monicDivisors_le_const_pow {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : F[X]), f ≠ 0 →
      (Nat.card (monicDivisors f) : ℝ) ≤ C * a ^ f.natDegree := by
  classical
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 : ℝ) ha
  obtain ⟨B, hB, hlin⟩ := exists_const_succ_le_pow ha
  let : Finite (Polynomial.degreeLT F K) :=
    Finite.of_equiv (Fin K → F) (Polynomial.degreeLTEquiv F K).toEquiv.symm
  let S : Finset F[X] := (Set.toFinite (Polynomial.degreeLT F K : Set F[X])).toFinset
  refine ⟨B ^ S.card, pow_pos (by linarith) _, fun f hf ↦ ?_⟩
  let T := (normalizedFactors f).toFinset
  let m : F[X] → ℕ := fun P ↦ (normalizedFactors f).count P
  have hprops (P : F[X]) (hP : P ∈ T) : Irreducible P ∧ P.Monic := by
    have ht := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hP)
    exact ⟨ht.1, ht.2.1⟩
  have hdeg (P : F[X]) (hP : P ∈ T) : 1 ≤ P.natDegree := by
    have hp := hprops P hP
    exact Nat.one_le_iff_ne_zero.mpr ((not_congr hp.2.natDegree_eq_zero).mpr hp.1.ne_one)
  have hterm (P : F[X]) (hP : P ∈ T) :
      (m P : ℝ) + 1 ≤ (if P.natDegree < K then B else 1) * a ^ (m P * P.natDegree) := by
    by_cases hsmall : P.natDegree < K
    · rw [ite_eq_left hsmall]
      exact (hlin (m P)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ha.le (Nat.le_mul_of_pos_right _ (hdeg P hP))) (by linarith))
    · rw [ite_eq_right hsmall, one_mul]
      have htwo : (m P : ℝ) + 1 ≤ (2 : ℝ) ^ m P := by
        simpa only [mul_one, one_add_one_eq_two, add_comm] using one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) (m P)
      calc
        (m P : ℝ) + 1 ≤ (2 : ℝ) ^ m P := htwo
        _ ≤ (a ^ P.natDegree) ^ m P :=
          pow_le_pow_left₀ (by norm_num) (hK.le.trans
            (pow_le_pow_right₀ ha.le (Nat.le_of_not_gt hsmall))) _
        _ = a ^ (m P * P.natDegree) := by rw [← pow_mul, Nat.mul_comm]
  have hsmall : (T.filter (fun P ↦ P.natDegree < K)).card ≤ S.card := by
    apply Finset.card_le_card
    intro P hP
    have hp := Finset.mem_filter.mp hP
    apply (Set.Finite.mem_toFinset _).mpr
    exact Polynomial.mem_degreeLT.mpr
      ((Polynomial.natDegree_lt_iff_degree_lt (hprops P hp.1).2.ne_zero).mp hp.2)
  have hsum : (∑ P ∈ T, m P * P.natDegree) = f.natDegree := sum_count_mul_natDegree hf
  calc
    (Nat.card (monicDivisors f) : ℝ) = ∏ P ∈ T, ((m P : ℝ) + 1) := by
      rw [card_monicDivisors_eq_prod hf, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one, T, m]
    _ ≤ ∏ P ∈ T, ((if P.natDegree < K then B else 1) * a ^ (m P * P.natDegree)) :=
      Finset.prod_le_prod₀ (fun P _ ↦ by positivity) hterm
    _ = (∏ P ∈ T, if P.natDegree < K then B else 1) * a ^ f.natDegree := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    _ = B ^ (T.filter (fun P ↦ P.natDegree < K)).card * a ^ f.natDegree := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    _ ≤ B ^ S.card * a ^ f.natDegree :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hsmall) (by positivity)

/-- In norm notation, the divisor count is bounded by every positive power of the norm. -/
theorem card_monicDivisors_le_const_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : F[X]), f ≠ 0 →
      (Nat.card (monicDivisors f) : ℝ) ≤
        C * (Nat.card F : ℝ) ^ (ε * (f.natDegree : ℝ)) := by
  let := Fintype.ofFinite F
  have hq : (1 : ℝ) < Nat.card F := by
    exact_mod_cast (show 1 < Nat.card F from by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  obtain ⟨C, hC, hbound⟩ := card_monicDivisors_le_const_pow (F := F)
    (Real.one_lt_rpow hq hε)
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  simpa only [Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ Nat.card F)] using hbound f hf

end ChowlaAndTwinPrimeOverFqT
