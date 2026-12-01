module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspScaling
open Matrix Matrix.SpecialLinearGroup KloostermanCosets CuspWidthArithmetic CuspStabilizer OnePoint
open scoped MatrixGroups
variable (q : ℕ) [NeZero q] (σ : SL2)

theorem sqrt_width_pos : 0 < Real.sqrt (width q σ : ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast width_pos q σ)

/-- The determinant-one positive diagonal matrix for width normalization. -/
def dilation : SL(2,ℝ) :=
  ⟨!![Real.sqrt (width q σ : ℝ),0;0,(Real.sqrt (width q σ : ℝ))⁻¹], by
    simp [Matrix.det_fin_two_of,(sqrt_width_pos q σ).ne']⟩

/-- The actual real width-normalized scaling matrix at sigma infinity. -/
def scaling : GL (Fin 2) ℝ := mapGL ℝ σ * mapGL ℝ (dilation q σ)

theorem scaling_det : (scaling q σ).det = 1 := by simp [scaling]

theorem scaling_infty : scaling q σ • (∞ : OnePoint ℝ) = cusp σ := by
  rw [scaling,mul_smul]
  have h : mapGL ℝ (dilation q σ) • (∞ : OnePoint ℝ) = ∞ :=
    OnePoint.smul_infty_eq_self_iff.mpr rfl
  rw [h]
  rfl

theorem dilation_inv_matrix : ((dilation q σ)⁻¹).val =
    !![(Real.sqrt (width q σ : ℝ))⁻¹,0;0,Real.sqrt (width q σ : ℝ)] := by
  rw [SL2_inv_expl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilation]

/-- Diagonal normalization turns unit translation into translation by the exact integral width. -/
theorem dilation_conjugates :
    mapGL ℝ (dilation q σ) * mapGL ℝ (translation 1) * (mapGL ℝ (dilation q σ))⁻¹ =
      mapGL ℝ (translation (width q σ)) := by
  rw [← (mapGL ℝ).map_inv (dilation q σ)]
  apply Units.ext
  simp only [Units.val_mul,mapGL_coe_matrix,Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply]
  rw [dilation_inv_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilation,translation,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.map_apply,Fin.sum_univ_two,(sqrt_width_pos q σ).ne',
      ← pow_two,Real.sq_sqrt (show 0 ≤ (width q σ : ℝ) by positivity)]

/-- The normalized real scaling conjugates unit translation to the actual Gamma0 generator. -/
theorem scaling_conjugates :
    scaling q σ * mapGL ℝ (translation 1) * (scaling q σ)⁻¹ = mapGL ℝ (generator q σ).val := by
  change (mapGL ℝ σ * mapGL ℝ (dilation q σ)) * mapGL ℝ (translation 1) *
    (mapGL ℝ σ * mapGL ℝ (dilation q σ))⁻¹ = mapGL ℝ (conjugateTranslation σ (width q σ))
  rw [_root_.mul_inv_rev]
  rw [show mapGL ℝ σ * mapGL ℝ (dilation q σ) * mapGL ℝ (translation 1) *
    ((mapGL ℝ (dilation q σ))⁻¹ * (mapGL ℝ σ)⁻¹) =
      mapGL ℝ σ * (mapGL ℝ (dilation q σ) * mapGL ℝ (translation 1) *
        (mapGL ℝ (dilation q σ))⁻¹) * (mapGL ℝ σ)⁻¹ by group]
  rw [dilation_conjugates]
  simp only [conjugateTranslation,map_mul,map_inv]

end DirichletWeylBound.CuspScaling
