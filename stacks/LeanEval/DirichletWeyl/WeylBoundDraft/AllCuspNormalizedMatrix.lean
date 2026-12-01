module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOrbitTransport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspNormalizedMatrix
open Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspKernelTerms
open HyperbolicQuotient CuspScaling
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual width-normalized real matrix between two cusp coordinates. -/
def matrix (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) : GL (Fin 2) ℝ :=
  (scaling q (RationalCuspAtlas.matrix j.val))⁻¹ * mapGL ℝ b.val *
    scaling q (RationalCuspAtlas.matrix i.val)

lemma determinant (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    (matrix χ i j b).det = 1 := by
  simp [matrix, scaling_det]

lemma transition_eq (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) (x r : ℝ) :
    transition χ i j (gamma0Projection q b) x r =
      matrix χ i j b • (⟨⟨x,Real.exp r⟩,Real.exp_pos r⟩ : UpperHalfPlane) := by
  simp only [transition, point, gamma0Projection_smul, matrix, mul_smul]
  rfl

lemma lowerLeft_zero_iff (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    matrix χ i j b 1 0 = 0 ↔
      mapGL ℝ b.val • CuspStabilizer.cusp (RationalCuspAtlas.matrix i.val) =
        CuspStabilizer.cusp (RationalCuspAtlas.matrix j.val) := by
  rw [← OnePoint.smul_infty_eq_self_iff]
  simp only [matrix, mul_smul, scaling_infty, inv_smul_eq_iff]

/-- Integral conjugate before applying the two exact cusp-width dilations. -/
def integralMatrix (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) : SL(2,ℤ) :=
  (RationalCuspAtlas.matrix j.val)⁻¹ * b.val * RationalCuspAtlas.matrix i.val

lemma matrix_factor (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    matrix χ i j b = mapGL ℝ ((dilation q (RationalCuspAtlas.matrix j.val))⁻¹) *
      mapGL ℝ (integralMatrix χ i j b) * mapGL ℝ (dilation q (RationalCuspAtlas.matrix i.val)) := by
  simp only [matrix, scaling, integralMatrix, map_mul, map_inv, _root_.mul_inv_rev]
  group

/-- The lower-left entry contains both exact cusp widths, without a central factor. -/
theorem lowerLeft_width (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    matrix χ i j b 1 0 =
      Real.sqrt (CuspWidthArithmetic.width q (RationalCuspAtlas.matrix j.val) : ℝ) *
      Real.sqrt (CuspWidthArithmetic.width q (RationalCuspAtlas.matrix i.val) : ℝ) *
      (integralMatrix χ i j b 1 0 : ℝ) := by
  rw [matrix_factor]
  change ((mapGL ℝ ((dilation q (RationalCuspAtlas.matrix j.val))⁻¹)).val *
    (mapGL ℝ (integralMatrix χ i j b)).val *
    (mapGL ℝ (dilation q (RationalCuspAtlas.matrix i.val))).val) 1 0 = _
  simp only [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    dilation_inv_matrix]
  simp [dilation, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  ring

/-- Off-cusp transporters have nonzero actual normalized lower-left entry. -/
theorem lowerLeft_ne_zero (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q)
    (hb : ¬AllCuspOrbitTransport.Linked χ i j (gamma0Projection q b)) :
    matrix χ i j b 1 0 ≠ 0 := by
  intro h
  exact hb ⟨b,rfl,(lowerLeft_zero_iff χ i j b).mp h⟩

/-- The exact imaginary coordinate, retaining both entries of the normalized bottom row. -/
theorem transition_im (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) (x r : ℝ) :
    (transition χ i j (gamma0Projection q b) x r).im =
      Real.exp r / ((matrix χ i j b 1 0 * x + matrix χ i j b 1 1)^2 +
        (matrix χ i j b 1 0 * Real.exp r)^2) := by
  rw [transition_eq, UpperHalfPlane.im_smul_eq_div_normSq]
  simp only [determinant, Units.val_one, abs_one, one_mul, UpperHalfPlane.mk_im]
  congr 1
  simp [UpperHalfPlane.denom, Complex.normSq, pow_two]

end DirichletWeylBound.AllCuspNormalizedMatrix
