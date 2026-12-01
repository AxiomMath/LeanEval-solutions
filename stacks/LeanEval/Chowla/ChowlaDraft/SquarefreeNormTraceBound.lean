module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerCharacterSumBound
public import LeanEval.Chowla.ChowlaDraft.SquarefreeNormKummerCover

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Square-root bound for squarefree norm-polynomial traces

Norm-polynomial traces attached to squarefree moduli satisfy a square-root bound with a constant uniform in the splitting extension.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section

/-- Actual squarefree norm-polynomial traces satisfy a square-root bound with a constant
uniform in the splitting extension, and depending only on the character order and modulus degree. -/
theorem norm_squarefree_normPolynomial_sum_le (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite F] [Fintype E]
    (P : F[X]) (hP : P.Monic) (hsq : Squarefree P)
    (χ : MulChar (AdjoinRoot P) ℂ) (hχ : χ ≠ 1)
    (p r : ℕ) [Fact p.Prime] [CharP E p]
    (hsplit : (P.map (algebraMap F E)).Splits)
    (hcardOrder : orderOf χ ∣ Nat.card E - 1)
    (hcard : Nat.card E = (p ^ r) ^ 2)
    (hr : (orderOf χ ^ 3 * P.natDegree + 3) ^ 2 < p ^ r) :
    ‖∑ x : E, χ (AdjoinRoot.mk P (normLinearPolynomial F E x))‖ ≤
      ((2 * (orderOf χ ^ 3 * P.natDegree + 1) + 1 + P.natDegree : ℕ) : ℝ) * (p ^ r : ℕ) := by
  obtain ⟨D, θ, hDm, hDm1, _, hθorder, _, hdegree, hrep, _⟩ :=
    exists_squarefree_norm_KummerCover F E P hP hsq hsplit χ hχ hcardOrder
  have hsum : (∑ x : E, χ (AdjoinRoot.mk P (normLinearPolynomial F E x))) =
      ∑ x : KummerRegularBase D, θ (D.rhsPolynomial.eval x) := by
    apply Finset.sum_congr_set {x : E | x ∉ Set.range D.point}
    · intro x hx
      rw [hrep, ite_eq_left]
      intro i hi
      exact hx ⟨i, hi.symm⟩
    · intro x hx
      rw [hrep, ite_eq_right]
      intro hx'
      apply hx
      rintro ⟨i, hi⟩
      exact hx' i hi.symm
  have hdeg : D.m ^ 2 * (∑ i, D.exponent i) ≤ orderOf χ ^ 3 * P.natDegree := by
    calc
      D.m ^ 2 * (∑ i, D.exponent i) ≤ D.m ^ 2 * (D.m * P.natDegree) :=
        Nat.mul_le_mul_left _ hdegree
      _ = D.m ^ 3 * P.natDegree := by ring
      _ = orderOf χ ^ 3 * P.natDegree := by rw [hDm]
  have hθ : θ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hθorder
    omega
  have hθm : θ ^ D.m = 1 := by rw [← hθorder]; exact pow_orderOf_eq_one θ
  have hthreshold : (D.m ^ 2 * (∑ i, D.exponent i) + 3) ^ 2 < p ^ r := by
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right hdeg 3) 2) hr
  rw [hsum]
  apply (norm_kummerRegular_character_sum_le D p r θ hθ hθm (hDm.symm ▸ hcardOrder)
    hcard hthreshold).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show 2 * (D.m ^ 2 * (∑ i, D.exponent i) + 1) + 1 + Fintype.card (Fin P.natDegree) ≤
    2 * (orderOf χ ^ 3 * P.natDegree + 1) + 1 + P.natDegree by simp only [Fintype.card_fin]; omega)

end
end ChowlaAndTwinPrimeOverFqT
