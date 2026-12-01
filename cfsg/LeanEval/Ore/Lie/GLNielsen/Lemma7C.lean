module

public import LeanEval.Ore.Lie.GLNielsen.Lemma7A

/-!
# Lemma 7 assembly (part C): the product `Λ' U'` is block upper triangular with blocks `A_i B_i`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {m k : ℕ}

section Prod

variable (A₁ B₁ : Matrix (Fin m) (Fin m) K) (A₂ B₂ : Matrix (Fin k) (Fin k) K)
  (Λ' U' : Matrix (Fin (m + k)) (Fin (m + k)) K)
  (hΛ : ∀ i j : Fin (m + k), ¬ (i.val < m ∧ m ≤ j.val) →
    Λ' i j = reix (fromBlocks A₁ 0 0 A₂) i j)
  (hU : ∀ i j : Fin (m + k), ¬ (i.val < m ∧ m ≤ j.val) →
    U' i j = reix (fromBlocks B₁ 0 0 B₂) i j)

include hΛ hU

theorem prod_blocks :
    ∃ C : Matrix (Fin m) (Fin k) K,
      (Λ' * U').submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks (A₁ * B₁) C 0 (A₂ * B₂) := by
  have l_cc : ∀ i l : Fin m, Λ' (Fin.castAdd k i) (Fin.castAdd k l) = A₁ i l := fun i l => by
    rw [hΛ _ _ (by simp only [Fin.coe_castAdd]; omega)]; simp
  have l_nc : ∀ (i : Fin k) (l : Fin m), Λ' (Fin.natAdd m i) (Fin.castAdd k l) = 0 := fun i l => by
    rw [hΛ _ _ (by simp only [Fin.coe_natAdd]; omega)]; simp
  have l_nn : ∀ i l : Fin k, Λ' (Fin.natAdd m i) (Fin.natAdd m l) = A₂ i l := fun i l => by
    rw [hΛ _ _ (by simp only [Fin.coe_natAdd]; omega)]; simp
  have u_cc : ∀ i l : Fin m, U' (Fin.castAdd k i) (Fin.castAdd k l) = B₁ i l := fun i l => by
    rw [hU _ _ (by simp only [Fin.coe_castAdd]; omega)]; simp
  have u_nc : ∀ (i : Fin k) (l : Fin m), U' (Fin.natAdd m i) (Fin.castAdd k l) = 0 := fun i l => by
    rw [hU _ _ (by simp only [Fin.coe_natAdd]; omega)]; simp
  have u_nn : ∀ i l : Fin k, U' (Fin.natAdd m i) (Fin.natAdd m l) = B₂ i l := fun i l => by
    rw [hU _ _ (by simp only [Fin.coe_natAdd]; omega)]; simp
  have hcc : ∀ i j : Fin m, (Λ' * U') (Fin.castAdd k i) (Fin.castAdd k j) = (A₁ * B₁) i j := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_add, l_cc, u_cc, u_nc, mul_zero,
      Finset.sum_const_zero, add_zero]
  have hnc : ∀ (i : Fin k) (j : Fin m), (Λ' * U') (Fin.natAdd m i) (Fin.castAdd k j) = 0 := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_add, l_nc, u_nc, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hnn : ∀ i j : Fin k, (Λ' * U') (Fin.natAdd m i) (Fin.natAdd m j) = (A₂ * B₂) i j := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_add, l_nc, l_nn, u_nn, zero_mul,
      Finset.sum_const_zero, zero_add]
  refine ⟨Matrix.of fun i j => (Λ' * U') (Fin.castAdd k i) (Fin.natAdd m j), ?_⟩
  ext (i | i) (j | j)
  · simp only [submatrix_apply, finSumFinEquiv_apply_left, fromBlocks_apply₁₁, hcc]
  · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      fromBlocks_apply₁₂, Matrix.of_apply]
  · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      fromBlocks_apply₂₁, hnc, Matrix.zero_apply]
  · simp only [submatrix_apply, finSumFinEquiv_apply_right, fromBlocks_apply₂₂, hnn]

end Prod

end CFSG.LeanEval.Ore.GLNielsen
