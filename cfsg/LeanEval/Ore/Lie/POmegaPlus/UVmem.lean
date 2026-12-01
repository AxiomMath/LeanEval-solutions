module

public import LeanEval.Ore.Lie.POmegaPlus.Data
public import LeanEval.Ore.Lie.POmegaPlus.Blocks

/-!
# Shape of block-triangular isometries in the hyperbolic order
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem uShape {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K}
    {P Q R : Matrix (Fin n) (Fin n) K} (hA : A = fromBlocks P Q 0 R)
    (hP : P.IsUpperTriangular) (hPd : ∀ i, P i i = 1)
    (hR : R.IsLowerTriangular) (hRd : ∀ i, R i i = 1) :
    (∀ i, A i i = 1) ∧ ∀ i j, hypPos n j < hypPos n i → A i j = 0 := by
  subst hA
  refine ⟨?_, ?_⟩
  · intro i
    rcases i with i | i <;> simp [hPd, hRd]
  · intro i j hij
    rcases i with i | i <;> rcases j with j | j <;> simp [hypPos] at hij ⊢
    · exact hP (show j < i from by omega)
    · omega
    · exact hR (show i < j from by omega)

theorem vShape {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K}
    {S T W : Matrix (Fin n) (Fin n) K} (hA : A = fromBlocks S 0 T W)
    (hS : S.IsLowerTriangular) (hSd : ∀ i, S i i = 1)
    (hW : W.IsUpperTriangular) (hWd : ∀ i, W i i = 1) :
    (∀ i, A i i = 1) ∧ ∀ i j, hypPos n i < hypPos n j → A i j = 0 := by
  subst hA
  refine ⟨?_, ?_⟩
  · intro i
    rcases i with i | i <;> simp [hSd, hWd]
  · intro i j hij
    rcases i with i | i <;> rcases j with j | j <;> simp [hypPos] at hij ⊢
    · exact hS (show i < j from by omega)
    · omega
    · exact hW (show j < i from by omega)

end CFSG.LeanEval.Ore
