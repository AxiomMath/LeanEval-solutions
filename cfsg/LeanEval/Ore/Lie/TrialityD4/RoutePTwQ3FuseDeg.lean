module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3FuseWit

/-!
# ³D₄(3): the degenerate-core data (`W1`: `S = -1`, `W2`: `S = u(1)`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.ClassicalInvolution.G2D4Models Matrix

variable {K : Type} [Field K] [CharP K 3]

local notation "gg" => (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)

theorem coe_negone : ((-1 : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = -1 := by
  ext i j; simp

theorem mat_w1a : gg * (gg * !![-1, 1; -1, -1]) * gg * (gg * !![-1, -1; 1, -1]) =
    (-1 : Matrix (Fin 2) (Fin 2) K) := by
  have h3 := three_eq' (K := K)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> first | ring1 | linear_combination (1 : K) * h3 | linear_combination (-1 : K) * h3 | linear_combination (2 : K) * h3 | linear_combination (-2 : K) * h3 | linear_combination (3 : K) * h3 | linear_combination (-3 : K) * h3 | linear_combination (4 : K) * h3 | linear_combination (-4 : K) * h3 | linear_combination (5 : K) * h3 | linear_combination (-5 : K) * h3

theorem mat_w1b : gg * (!![0, 1; -1, 0] * (gg * !![-1, 1; -1, -1]).adjugate *
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K).adjugate) * gg = gg * !![-1, -1; 1, -1] := by
  have h3 := three_eq' (K := K)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> first | ring1 | linear_combination (1 : K) * h3 | linear_combination (-1 : K) * h3 | linear_combination (2 : K) * h3 | linear_combination (-2 : K) * h3 | linear_combination (3 : K) * h3 | linear_combination (-3 : K) * h3 | linear_combination (4 : K) * h3 | linear_combination (-4 : K) * h3 | linear_combination (5 : K) * h3 | linear_combination (-5 : K) * h3

theorem mat_w2a : gg * (gg * !![0, 1; 1, -1]) * gg * (gg * !![1, -1; 1, 1]) =
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) := by
  have h3 := three_eq' (K := K)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> first | ring1 | linear_combination (1 : K) * h3 | linear_combination (-1 : K) * h3 | linear_combination (2 : K) * h3 | linear_combination (-2 : K) * h3 | linear_combination (3 : K) * h3 | linear_combination (-3 : K) * h3 | linear_combination (4 : K) * h3 | linear_combination (-4 : K) * h3 | linear_combination (5 : K) * h3 | linear_combination (-5 : K) * h3

theorem mat_w2b : (gg * !![0, 1; -1, -1] * gg) * (gg * (!![0, 1; -1, 0] * (gg * !![0, 1; 1, -1]).adjugate *
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K).adjugate) * gg) *
      (!![0, 1; -1, -1] : Matrix (Fin 2) (Fin 2) K).adjugate = gg * !![1, -1; 1, 1] := by
  have h3 := three_eq' (K := K)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> first | ring1 | linear_combination (1 : K) * h3 | linear_combination (-1 : K) * h3 | linear_combination (2 : K) * h3 | linear_combination (-2 : K) * h3 | linear_combination (3 : K) * h3 | linear_combination (-3 : K) * h3 | linear_combination (4 : K) * h3 | linear_combination (-4 : K) * h3 | linear_combination (5 : K) * h3 | linear_combination (-5 : K) * h3

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
