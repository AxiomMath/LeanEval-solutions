module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeOverlap
public import LeanEval.Chowla.ChowlaDraft.DivisorBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Uniform divisor-label estimates and degree bounds for derivative cross numerators. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators Classical

variable {F : Type*} [Field F]

/-- The rational derivative numerator has degree at most the sum of the input degrees,
including when one of the inputs or the derivative numerator vanishes. -/
theorem natDegree_rationalDerivNumerator_le (a M : F[X]) :
    (rationalDerivNumerator a M).natDegree ≤ a.natDegree + M.natDegree := by
  unfold rationalDerivNumerator
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (Nat.add_le_add_right
      ((natDegree_derivative_le a).trans (Nat.sub_le _ _)) _)
  · exact natDegree_mul_le.trans (Nat.add_le_add_left
      ((natDegree_derivative_le M).trans (Nat.sub_le _ _)) _)

/-- Cross-numerator degree is controlled by the two affine input pairs. -/
theorem natDegree_derivativeCrossNumerator_le (ai Mi aj Mj : F[X]) :
    (derivativeCrossNumerator ai Mi aj Mj).natDegree ≤
      max (2 * Mj.natDegree + ai.natDegree + Mi.natDegree)
        (2 * Mi.natDegree + aj.natDegree + Mj.natDegree) := by
  unfold derivativeCrossNumerator
  apply (natDegree_sub_le _ _).trans
  apply max_le_max
  · exact natDegree_mul_le.trans (by
      rw [natDegree_pow]
      simpa only [Nat.add_assoc] using Nat.add_le_add_left
        (natDegree_rationalDerivNumerator_le ai Mi) (2 * Mj.natDegree))
  · exact natDegree_mul_le.trans (by
      rw [natDegree_pow]
      simpa only [Nat.add_assoc] using Nat.add_le_add_left
        (natDegree_rationalDerivNumerator_le aj Mj) (2 * Mi.natDegree))

/-- Four affine inputs of degree at most `N` give a cross numerator of degree at most `4N`. -/
theorem natDegree_derivativeCrossNumerator_le_four_mul {ai Mi aj Mj : F[X]} {N : ℕ}
    (hai : ai.natDegree ≤ N) (hMi : Mi.natDegree ≤ N)
    (haj : aj.natDegree ≤ N) (hMj : Mj.natDegree ≤ N) :
    (derivativeCrossNumerator ai Mi aj Mj).natDegree ≤ 4 * N := by
  apply (natDegree_derivativeCrossNumerator_le ai Mi aj Mj).trans
  apply max_le <;> omega

variable [Finite F]

/-- A fixed finite tuple of nonzero polynomials has a uniformly subexponential number of
monic divisor tuples if its total degree is at most linear in `d`. -/
theorem prod_card_monicDivisors_le_const_rpow {ι : Type*} [Fintype ι]
    (B γ : ℝ) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (Q : ι → F[X]),
      (∀ i, Q i ≠ 0) → (∑ i, ((Q i).natDegree : ℝ)) ≤ B * d →
      (∏ i, (Nat.card (monicDivisors (Q i)) : ℝ)) ≤
        C * (Nat.card F : ℝ) ^ (γ * (d : ℝ)) := by
  have hBp : 0 < B + 1 := by linarith
  let ε := γ / (B + 1)
  have hε : 0 < ε := div_pos hγ hBp
  obtain ⟨D, hD, hb⟩ := card_monicDivisors_le_const_rpow (F := F) ε hε
  refine ⟨D ^ Fintype.card ι, pow_pos hD _, fun d Q hQ hdeg => ?_⟩
  have hq : 1 ≤ (Nat.card F : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := F))
  have hq0 : 0 < (Nat.card F : ℝ) := lt_of_lt_of_le zero_lt_one hq
  have he : ε * (∑ i, ((Q i).natDegree : ℝ)) ≤ γ * d := by
    calc
      _ ≤ ε * ((B + 1) * d) := mul_le_mul_of_nonneg_left
        (hdeg.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d))) hε.le
      _ = γ * d := by rw [← mul_assoc, div_mul_cancel₀ _ hBp.ne']
  calc
    _ ≤ ∏ i, (D * (Nat.card F : ℝ) ^ (ε * ((Q i).natDegree : ℝ))) :=
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hb (Q i) (hQ i))
    _ = D ^ Fintype.card ι *
        (Nat.card F : ℝ) ^ (ε * (∑ i, ((Q i).natDegree : ℝ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        ← Real.rpow_sum_of_pos hq0, ← Finset.mul_sum]
    _ ≤ D ^ Fintype.card ι * (Nat.card F : ℝ) ^ (γ * (d : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq he) (pow_nonneg hD.le _)

end ChowlaAndTwinPrimeOverFqT
