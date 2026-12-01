module

public import LeanEval.Ore.Lie.PSU.RankGauss.Defs

/-!
# Piece C3, base case: a commutator witness in `SU_4(4)`

`[A, B] = 1 + E₀₃`, with `A, B` matrices over the field with 4 elements (given by `ω² + ω + 1 = 0`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Q2T

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}

/-- first witness -/
@[expose] def mA (ω : K) : Matrix (Fin 4) (Fin 4) K :=
  !![0, ω ^ 2, 0, 0; ω, ω ^ 2, 0, 0; 0, 0, 0, ω; 0, 0, ω ^ 2, ω]

/-- second witness -/
@[expose] def mB (ω : K) : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, ω ^ 2, 1; 0, 1, 0, ω; 0, 0, 1, 0; 0, 0, 0, 1]

/-- the transvection `1 + E₀₃` -/
@[expose] def mT : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem Jn4 : (Jn 4 : Matrix (Fin 4) (Fin 4) K) =
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jn]

variable {ω : K} (h2 : (2 : K) = 0) (hω : ω ^ 2 + ω + 1 = 0) (hσ : ∀ x, σ x = x ^ 2)

include h2 hω hσ

theorem uni_mA : adjN σ (mA ω) * Jn 4 * mA ω = Jn 4 := by
  rw [Jn4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjN, mA, hσ, Matrix.mul_apply, Fin.sum_univ_four] <;> skip
  all_goals first
    | linear_combination (0) * hω + (0) * h2
    | linear_combination (ω - 1) * hω + (0) * h2
    | linear_combination (ω^4 - ω^3 + ω - 1) * hω + (0) * h2
    | linear_combination (2*ω^3 - 2*ω^2 + 2) * hω + (-ω - 1) * h2
    | linear_combination (2*ω^2 - 2*ω) * hω + (ω) * h2

theorem uni_mB : adjN σ (mB ω) * Jn 4 * mB ω = Jn 4 := by
  rw [Jn4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjN, mB, hσ, Matrix.mul_apply, Fin.sum_univ_four] <;> skip
  all_goals first
    | linear_combination (0) * hω + (0) * h2
    | linear_combination (ω^2 - ω) * hω + (ω) * h2
    | linear_combination (2) * hω + (-ω - 1) * h2
    | linear_combination (0) * hω + (1) * h2

theorem comm_mAB : mA ω * mB ω = mT * mB ω * mA ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mA, mB, mT, Matrix.mul_apply, Fin.sum_univ_four] <;> skip
  all_goals first
    | (left; linear_combination h2)
    | linear_combination (0) * hω + (0) * h2
    | linear_combination (-2) * hω + (ω + 1) * h2
    | linear_combination (0) * hω + (-ω) * h2
    | linear_combination (ω - 2) * hω + (ω + 1) * h2

theorem det_mA : (mA ω).det = 1 := by
  simp [mA, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  all_goals first
    | linear_combination (ω^4 - ω^3 + ω - 1) * hω + (0) * h2

theorem det_mB : (mB ω).det = 1 := by
  simp [mB, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  all_goals first
    | linear_combination (0) * hω + (0) * h2

end CFSG.LeanEval.Ore.SUn.Q2T
