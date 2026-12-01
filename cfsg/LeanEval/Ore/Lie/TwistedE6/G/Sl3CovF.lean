module

public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Cov9Shapes
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Transfer of `CovAt` along a ring hom `GF9 →+* F` to `SL₃(F)`
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open M3 Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F] (f : GF9 →+* F)

/-- the `SL₃(F)` element with matrix `f(X)` -/
@[expose] def slF (X : M3 GF9) (hX : det3 X = 1) : SL(3, F) :=
  ⟨toMat (M3.map f X), by rw [det_toMat, det3_map, hX, map_one]⟩

theorem slF_val (X : M3 GF9) (hX : det3 X = 1) :
    (slF f X hX : Matrix (Fin 3) (Fin 3) F) = toMat (M3.map f X) := rfl

theorem det3_adj (X : M3 GF9) : det3 (adj3 X) = det3 X ^ 2 := by
  simp only [det3, adj3]; ring

theorem det3_mul (X Y : M3 GF9) : det3 (mul3 X Y) = det3 X * det3 Y := by
  apply (M3.det_toMat _).symm.trans
  rw [toMat_mul, Matrix.det_mul, det_toMat, det_toMat]

theorem slF_mul (X Y : M3 GF9) (hX : det3 X = 1) (hY : det3 Y = 1) (hXY : det3 (mul3 X Y) = 1) :
    slF f (mul3 X Y) hXY = slF f X hX * slF f Y hY := by
  apply Subtype.ext
  simp only [slF_val, Matrix.SpecialLinearGroup.coe_mul, ← mul3_map, toMat_mul]

theorem slF_one (h : det3 (⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩ : M3 GF9) = 1) :
    slF f ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩ h = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slF_val, toMat, M3.map]

theorem slF_adj (X : M3 GF9) (hX : det3 X = 1) (hA : det3 (adj3 X) = 1) :
    slF f (adj3 X) hA = (slF f X hX)⁻¹ := by
  have h1 : det3 (mul3 X (adj3 X)) = 1 := by rw [det3_mul, hX, hA, one_mul]
  have h2 : slF f (mul3 X (adj3 X)) h1 = slF f X hX * slF f (adj3 X) hA := slF_mul f _ _ hX hA h1
  have h3 : mul3 X (adj3 X) = ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩ := mul3_adj_of_det X hX
  have h4 : slF f (mul3 X (adj3 X)) h1 = 1 := by
    apply Subtype.ext
    rw [slF_val, h3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, M3.map]
  rw [h4] at h2
  exact (inv_eq_of_mul_eq_one_right h2.symm).symm

/-- the cover statement in `SL₃(F)` -/
theorem covAt_slF {c e T : M3 GF9} (hc : det3 c = 1) (he : det3 e = 1) (hT : det3 T = 1)
    (h : CovAt c e T) :
    ∃ P Q : SL(3, F), slF f T hT = P * slF f c hc * P⁻¹ * (Q * slF f e he * Q⁻¹) := by
  obtain ⟨P0, Q0, hP, hQ, hTe⟩ := h
  have hPa : det3 (adj3 P0) = 1 := by rw [det3_adj, hP]; norm_num
  have hQa : det3 (adj3 Q0) = 1 := by rw [det3_adj, hQ]; norm_num
  refine ⟨slF f P0 hP, slF f Q0 hQ, ?_⟩
  subst hTe
  have hX1 : det3 (mul3 c (adj3 P0)) = 1 := by rw [det3_mul, hc, hPa, one_mul]
  have hX2 : det3 (mul3 P0 (mul3 c (adj3 P0))) = 1 := by rw [det3_mul, hP, hX1, one_mul]
  have hY1 : det3 (mul3 e (adj3 Q0)) = 1 := by rw [det3_mul, he, hQa, one_mul]
  have hY2 : det3 (mul3 Q0 (mul3 e (adj3 Q0))) = 1 := by rw [det3_mul, hQ, hY1, one_mul]
  rw [slF_mul f _ _ hX2 hY2 hT, slF_mul f _ _ hP hX1 hX2, slF_mul f _ _ hc hPa hX1,
    slF_mul f _ _ hQ hY1 hY2, slF_mul f _ _ he hQa hY1, slF_adj f P0 hP hPa, slF_adj f Q0 hQ hQa]
  simp only [mul_assoc]

end CFSG.LeanEval.Ore.TwistedE6Core
