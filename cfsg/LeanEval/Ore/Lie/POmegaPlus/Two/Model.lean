module

public import LeanEval.Ore.Lie.POmegaPlus.Normalizes
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# `Ω⁺₄`: the model `K²⊗K² = M₂(K)`

The hyperbolic space `Fin 2 ⊕ Fin 2 → K` with `Q = x₀y₀ + x₁y₁` is identified with `2×2` matrices,
`Q = det`, via `X(v) = !![x₀, x₁; -y₁, y₀]`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

/-- The matrix attached to a vector; `Q v = det (toM v)`. -/
@[expose] def toM (v : Fin 2 ⊕ Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![v (Sum.inl 0), v (Sum.inl 1); -v (Sum.inr 1), v (Sum.inr 0)]

@[expose] def ofM (X : Matrix (Fin 2) (Fin 2) K) : Fin 2 ⊕ Fin 2 → K :=
  Sum.elim ![X 0 0, X 0 1] ![X 1 1, -X 1 0]

theorem toM_ofM (X : Matrix (Fin 2) (Fin 2) K) : toM (ofM X) = X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, ofM]

theorem ofM_toM (v : Fin 2 ⊕ Fin 2 → K) : ofM (toM v) = v := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [toM, ofM]

theorem toM_add (v w : Fin 2 ⊕ Fin 2 → K) : toM (v + w) = toM v + toM w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM] <;> ring

theorem ofM_add (X Y : Matrix (Fin 2) (Fin 2) K) : ofM (X + Y) = ofM X + ofM Y := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [ofM] <;> ring

theorem ofM_smul (c : K) (X : Matrix (Fin 2) (Fin 2) K) : ofM (c • X) = c • ofM X := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [ofM]

theorem toM_smul (c : K) (v : Fin 2 ⊕ Fin 2 → K) : toM (c • v) = c • toM v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM]

theorem quad_eq_det (v : Fin 2 ⊕ Fin 2 → K) : StatedQuadPlus 2 K v = (toM v).det := by
  simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, Matrix.det_fin_two, toM, Fin.sum_univ_two]

end CFSG.LeanEval.Ore
