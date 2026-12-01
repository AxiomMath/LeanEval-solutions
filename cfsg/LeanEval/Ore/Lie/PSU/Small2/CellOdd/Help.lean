module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Phi
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Helpers for the det-class step (odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- `det (Jm (l†)⁻¹ Jm) = σ(det l)⁻¹` -/
theorem det_Dm (l : GL (Fin m) K) :
    (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m).det =
      (σ (l : Matrix (Fin m) (Fin m) K).det)⁻¹ := by
  have j := congrArg Matrix.det (Jm_mul_Jm (K := K) m)
  rw [det_mul, det_one] at j
  have hl : (((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).det =
      ((l : Matrix (Fin m) (Fin m) K).det)⁻¹ := by
    have := congrArg Matrix.det (show ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      (l : Matrix (Fin m) (Fin m) K) = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    rw [det_mul, det_one] at this
    exact eq_inv_of_mul_eq_one_left this
  rw [det_mul, det_mul, det_adjM, hl, map_inv₀]
  calc _ = ((Jm K m).det * (Jm K m).det) * (σ (l : Matrix (Fin m) (Fin m) K).det)⁻¹ := by ring
    _ = _ := by rw [j, one_mul]

/-- `T + T† = −Y2 Y2†` for `T = Y1 J` -/
theorem T_rel (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K)
    (h : Jm K m * Y1 + adjM σ Y1 * Jm K m + Jm K m * Y2 * adjM σ Y2 * Jm K m = 0) :
    Y1 * Jm K m + adjM σ (Y1 * Jm K m) = -(Y2 * adjM σ Y2) := by
  have h2 := congrArg (fun M => Jm K m * M * Jm K m) h
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h2
  rw [adjM_mul, adjM_Jm]
  have e1 : Jm K m * (Jm K m * Y1) * Jm K m = Y1 * Jm K m := by
    rw [← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul]
  have e2 : Jm K m * (adjM σ Y1 * Jm K m) * Jm K m = Jm K m * adjM σ Y1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Jm_mul_Jm, Matrix.mul_one]
  have e3 : Jm K m * (Jm K m * Y2 * adjM σ Y2 * Jm K m) * Jm K m = Y2 * adjM σ Y2 := by
    have : Jm K m * (Jm K m * Y2 * adjM σ Y2 * Jm K m) * Jm K m =
        (Jm K m * Jm K m) * (Y2 * adjM σ Y2) * (Jm K m * Jm K m) := by
      simp only [Matrix.mul_assoc]
    rw [this, Jm_mul_Jm, Matrix.one_mul, Matrix.mul_one]
  rw [e1, e2, e3] at h2
  exact eq_neg_of_add_eq_zero_left h2

end CFSG.LeanEval.Ore.SUn.Cell
