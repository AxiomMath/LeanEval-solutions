module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Block decomposition of regular unit triangular matrices along `Fin (m+2) ≃ Fin m ⊕ Fin 2`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type} [Field K] {m : ℕ}

theorem regLower_blocks (L : Matrix (Fin (m+2)) (Fin (m+2)) K) (hL : RegUnitLower L) :
    ∃ (L11 : Matrix (Fin m) (Fin m) K) (L21 : Matrix (Fin 2) (Fin m) K) (l : K),
      RegUnitLower L11 ∧ l ≠ 0 ∧
      L.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks L11 0 L21 !![1, 0; l, 1] := by
  obtain ⟨hL0, hL1, hL2⟩ := hL
  obtain ⟨Ls, hLs⟩ : ∃ Ls : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K,
      Ls = L.submatrix (finSumFinEquiv : Fin m ⊕ Fin 2 ≃ Fin (m+2)) finSumFinEquiv := ⟨_, rfl⟩
  rw [← hLs]
  refine ⟨Ls.toBlocks₁₁, Ls.toBlocks₂₁, L (Fin.natAdd m 1) (Fin.natAdd m 0), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, hLs, Matrix.submatrix_apply, finSumFinEquiv_apply_left]
    exact hL0 _ _ (by simp only [Fin.lt_def, Fin.coe_castAdd] at hij ⊢; exact hij)
  · intro i
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, hLs, Matrix.submatrix_apply, finSumFinEquiv_apply_left]
    exact hL1 _
  · intro i j hij
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, hLs, Matrix.submatrix_apply, finSumFinEquiv_apply_left]
    exact hL2 _ _ (by simpa using hij)
  · exact hL2 _ _ (by simp)
  · have h12 : Ls.toBlocks₁₂ = 0 := by
      ext i j
      simp only [Matrix.toBlocks₁₂, Matrix.of_apply, hLs, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Matrix.zero_apply]
      exact hL0 _ _ (by simp [Fin.lt_def]; omega)
    have h22 : Ls.toBlocks₂₂ = !![1, 0; L (Fin.natAdd m 1) (Fin.natAdd m 0), 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.toBlocks₂₂, hLs, Matrix.submatrix_apply, finSumFinEquiv_apply_right, hL1, hL0 _ _ (show (Fin.natAdd m (0 : Fin 2)) < Fin.natAdd m 1 by simp [Fin.lt_def])]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Ls]
    rw [h12, h22]

theorem regUpper_blocks (U : Matrix (Fin (m+2)) (Fin (m+2)) K) (hU : RegUnitUpper U) :
    ∃ (U11 : Matrix (Fin m) (Fin m) K) (U12 : Matrix (Fin m) (Fin 2) K) (u : K),
      RegUnitUpper U11 ∧ u ≠ 0 ∧
      U.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks U11 U12 0 !![1, u; 0, 1] := by
  obtain ⟨hU0, hU1, hU2⟩ := hU
  obtain ⟨Us, hUs⟩ : ∃ Us : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K,
      Us = U.submatrix (finSumFinEquiv : Fin m ⊕ Fin 2 ≃ Fin (m+2)) finSumFinEquiv := ⟨_, rfl⟩
  rw [← hUs]
  refine ⟨Us.toBlocks₁₁, Us.toBlocks₁₂, U (Fin.natAdd m 0) (Fin.natAdd m 1), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, hUs, Matrix.submatrix_apply, finSumFinEquiv_apply_left]
    exact hU0 _ _ (by simp only [Fin.lt_def, Fin.coe_castAdd] at hij ⊢; exact hij)
  · intro i
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, hUs, Matrix.submatrix_apply, finSumFinEquiv_apply_left]
    exact hU1 _
  · intro i j hij
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, hUs, Matrix.submatrix_apply, finSumFinEquiv_apply_left]
    exact hU2 _ _ (by simpa using hij)
  · exact hU2 _ _ (by simp)
  · have h21 : Us.toBlocks₂₁ = 0 := by
      ext i j
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, hUs, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Matrix.zero_apply]
      exact hU0 _ _ (by simp [Fin.lt_def]; omega)
    have h22 : Us.toBlocks₂₂ = !![1, U (Fin.natAdd m 0) (Fin.natAdd m 1); 0, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.toBlocks₂₂, hUs, Matrix.submatrix_apply, finSumFinEquiv_apply_right, hU1, hU0 _ _ (show (Fin.natAdd m (1 : Fin 2)) > Fin.natAdd m 0 by simp [Fin.lt_def])]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Us]
    rw [h21, h22]

end CFSG.LeanEval.Ore
