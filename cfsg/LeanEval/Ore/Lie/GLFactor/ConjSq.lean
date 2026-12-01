module

public import LeanEval.Ore.Lie.GLFactor.FromCyc
public import LeanEval.Ore.Lie.PSL.CyclicFactor

/-!
# Two cyclic matrices with equal characteristic polynomial are conjugate by an element of square determinant
(odd `q`, provided some `f(c)` is a non-square: use `c - s ∈ K[s]ˣ`).
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {n : ℕ} {K : Type} [Field K] [Finite K]

theorem conj_with_square_det (h2 : (2 : K) ≠ 0) (s s' : GL (Fin n) K) (v w : Fin n → K)
    (hv : IsCyclicVec (s : Matrix (Fin n) (Fin n) K) v) (hw : IsCyclicVec (s' : Matrix (Fin n) (Fin n) K) w)
    (hcp : (s : Matrix (Fin n) (Fin n) K).charpoly = (s' : Matrix (Fin n) (Fin n) K).charpoly)
    (hadj : ∃ c : K, (s : Matrix (Fin n) (Fin n) K).charpoly.eval c ≠ 0 ∧
      ¬ IsSquare ((s : Matrix (Fin n) (Fin n) K).charpoly.eval c)) :
    ∃ g₀ : GL (Fin n) K, g₀ * s * g₀⁻¹ = s' ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) := by
  classical
  obtain ⟨P, hP⟩ := exists_conj_of_cyclic (s : Matrix (Fin n) (Fin n) K) (s' : Matrix (Fin n) (Fin n) K) v w hv hw hcp
  have hPgl : s' = P * s * P⁻¹ := Units.ext (by simpa using hP)
  by_cases hsq : IsSquare ((P : Matrix (Fin n) (Fin n) K).det)
  · exact ⟨P, hPgl.symm, hsq⟩
  · obtain ⟨c, hc0, hcn⟩ := hadj
    have hdetZ : ((c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K))).det =
        (s : Matrix (Fin n) (Fin n) K).charpoly.eval c := by
      rw [Matrix.eval_charpoly]; simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    have hZu : IsUnit (c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K)) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdetZ]; exact isUnit_iff_ne_zero.2 hc0
    have hcomm : (hZu.unit : GL (Fin n) K) * s = s * hZu.unit := by
      apply Units.ext
      show (c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K)) * (s : Matrix (Fin n) (Fin n) K) =
        (s : Matrix (Fin n) (Fin n) K) * (c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K))
      simp [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    refine ⟨P * hZu.unit, ?_, ?_⟩
    · calc P * hZu.unit * s * (P * hZu.unit)⁻¹ = P * (hZu.unit * s * hZu.unit⁻¹) * P⁻¹ := by group
        _ = P * s * P⁻¹ := by rw [hcomm]; group
        _ = s' := hPgl.symm
    · rw [Units.val_mul, Matrix.det_mul]
      have : (hZu.unit : Matrix (Fin n) (Fin n) K).det = (s : Matrix (Fin n) (Fin n) K).charpoly.eval c := hdetZ
      rw [this]
      exact isSquare_mul_of_not_isSquare h2 hsq hcn

end CFSG.LeanEval.Ore
