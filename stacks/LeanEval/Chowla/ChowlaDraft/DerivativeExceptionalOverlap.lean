module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeOverlapLabels
public import LeanEval.Chowla.ChowlaDraft.OverlapDivisorBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Uniform exceptional-overlap estimate from divisor labels and derivative distribution. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F] [Finite F]

/-- The large-overlap derivative count, uniformly for a linearly bounded total cross degree. -/
theorem derivative_overlap_bound {p : ℕ} [Fact p.Prime] [CharP F p]
    {ι : Type*} (s : Finset (ι × ι)) (B γ : ℝ) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d L : ℕ) (a M : ι → F[X]), 0 < d →
      (∀ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2) ≠ 0) →
      (∑ ij : s, ((derivativeCrossNumerator (a ij.val.1) (M ij.val.1)
        (a ij.val.2) (M ij.val.2)).natDegree : ℝ)) ≤ B * d →
      (Nat.card {v : monicDerivativeSet F d //
        L ≤ (derivativeOverlapModulus s a M v.val).natDegree} : ℝ) ≤
      C * (Nat.card F : ℝ) ^ (γ * d) * Nat.card (monicDerivativeSet F d) *
        (Nat.card F : ℝ) ^ (-((min L ((d - 1) / p) : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := prod_card_monicDivisors_le_const_rpow (F := F) (ι := s) B γ hB hγ
  refine ⟨C, hC, ?_⟩
  intro d L a M hd hQ hdeg
  let Q : s → F[X] := fun ij => derivativeCrossNumerator
    (a ij.val.1) (M ij.val.1) (a ij.val.2) (M ij.val.2)
  have hlabels : (Nat.card (overlapDivisorLabels s a M) : ℝ) ≤
      C * (Nat.card F : ℝ) ^ (γ * d) := by
    rw [card_overlapDivisorLabels, Nat.cast_prod]
    exact hb d Q (fun ij => hQ ij.val ij.property) hdeg
  have hc := card_large_derivative_overlap_mul_pow_min_le s a M hQ hd L (p := p)
  have hcr : (Nat.card {v : monicDerivativeSet F d //
      L ≤ (derivativeOverlapModulus s a M v.val).natDegree} : ℝ) *
      (Nat.card F : ℝ) ^ min L ((d - 1) / p) ≤
      (Nat.card (overlapDivisorLabels s a M) : ℝ) * Nat.card (monicDerivativeSet F d) := by
    exact_mod_cast hc
  have hq : 0 < (Nat.card F : ℝ) := by exact_mod_cast (Nat.card_pos (α := F))
  have hm := hcr.trans (mul_le_mul_of_nonneg_right hlabels (Nat.cast_nonneg _))
  rw [Real.rpow_neg hq.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hq _)).mpr hm

omit [Finite F] in
/-- A uniform common degree bound on the affine inputs supplies the required cross-degree bound. -/
theorem sum_natDegree_derivativeCrossNumerator_le {ι : Type*} (s : Finset (ι × ι))
    (a M : ι → F[X]) {N : ℕ} (ha : ∀ i, (a i).natDegree ≤ N)
    (hM : ∀ i, (M i).natDegree ≤ N) :
    (∑ ij : s, ((derivativeCrossNumerator (a ij.val.1) (M ij.val.1)
      (a ij.val.2) (M ij.val.2)).natDegree : ℝ)) ≤ s.card * (4 * (N : ℝ)) := by
  calc
    _ ≤ ∑ _ij : s, (4 * (N : ℝ)) := Finset.sum_le_sum (fun ij _ => by
      exact_mod_cast natDegree_derivativeCrossNumerator_le_four_mul
        (ha ij.val.1) (hM ij.val.1) (ha ij.val.2) (hM ij.val.2))
    _ = _ := by simp

omit [Finite F] in
/-- Real linear bounds on the affine degrees bound the total cross degree. -/
theorem sum_natDegree_derivativeCrossNumerator_le_real {ι : Type*} (s : Finset (ι × ι))
    (a M : ι → F[X]) (d : ℕ) (A H : ℝ)
    (ha : ∀ i, ((a i).natDegree : ℝ) ≤ A * d)
    (hM : ∀ i, ((M i).natDegree : ℝ) ≤ H * d) :
    (∑ ij : s, ((derivativeCrossNumerator (a ij.val.1) (M ij.val.1)
      (a ij.val.2) (M ij.val.2)).natDegree : ℝ)) ≤ (s.card * (A + 3 * H)) * d := by
  have hb (i j : ι) : ((derivativeCrossNumerator (a i) (M i) (a j) (M j)).natDegree : ℝ) ≤
      (A + 3 * H) * d := by
    have h := natDegree_derivativeCrossNumerator_le (a i) (M i) (a j) (M j)
    have hc : ((derivativeCrossNumerator (a i) (M i) (a j) (M j)).natDegree : ℝ) ≤
        max (2 * ((M j).natDegree : ℝ) + (a i).natDegree + (M i).natDegree)
          (2 * ((M i).natDegree : ℝ) + (a j).natDegree + (M j).natDegree) := by
      exact_mod_cast h
    apply hc.trans
    apply max_le <;> nlinarith [ha i, ha j, hM i, hM j]
  calc
    _ ≤ ∑ _ij : s, ((A + 3 * H) * d) := Finset.sum_le_sum (fun ij _ => hb ij.val.1 ij.val.2)
    _ = _ := by simp [mul_assoc]

/-- Uniform overlap estimate under separate linear bounds on numerator and modulus degrees. -/
theorem derivative_overlap_bound_of_affine_degree_bounds
    {p : ℕ} [Fact p.Prime] [CharP F p] {ι : Type*} (s : Finset (ι × ι))
    (A H γ : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d L : ℕ) (a M : ι → F[X]), 0 < d →
      (∀ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2) ≠ 0) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A * d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H * d) →
      (Nat.card {v : monicDerivativeSet F d //
        L ≤ (derivativeOverlapModulus s a M v.val).natDegree} : ℝ) ≤
      C * (Nat.card F : ℝ) ^ (γ * d) * Nat.card (monicDerivativeSet F d) *
        (Nat.card F : ℝ) ^ (-((min L ((d - 1) / p) : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := derivative_overlap_bound (F := F) (p := p) s
    (s.card * (A + 3 * H)) γ (by positivity) hγ
  exact ⟨C, hC, fun d L a M hd hQ ha hM =>
    hb d L a M hd hQ (sum_natDegree_derivativeCrossNumerator_le_real s a M d A H ha hM)⟩

end ChowlaAndTwinPrimeOverFqT
