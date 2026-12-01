module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspWidthArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspConjugate
open Matrix Matrix.SpecialLinearGroup CuspScaling CuspWidthArithmetic
open scoped MatrixGroups
variable (q : ℕ) [NeZero q] (σ τ γ : SL(2,ℤ))

/-- The actual change of normalized cusp coordinates under an integral matrix. -/
def normalized : GL (Fin 2) ℝ := (scaling q τ)⁻¹ * mapGL ℝ γ * scaling q σ

theorem normalized_det : (normalized q σ τ γ).det = 1 := by
  simp [normalized,scaling_det]

theorem diagonal_factorization : normalized q σ τ γ =
    mapGL ℝ ((dilation q τ)⁻¹) * mapGL ℝ (τ⁻¹ * γ * σ) * mapGL ℝ (dilation q σ) := by
  simp only [normalized,scaling,map_mul,map_inv]
  group

/-- The lower-left entry retains the integral separation of distinct cusps. -/
theorem lower_left : normalized q σ τ γ 1 0 =
    Real.sqrt (width q τ : ℝ) * Real.sqrt (width q σ : ℝ) * ((τ⁻¹ * γ * σ) 1 0 : ℝ) := by
  rw [diagonal_factorization]
  change (((mapGL ℝ ((dilation q τ)⁻¹)).val * (mapGL ℝ (τ⁻¹ * γ * σ)).val) *
    (mapGL ℝ (dilation q σ)).val) 1 0 = _
  simp only [mapGL_coe_matrix,Matrix.SpecialLinearGroup.map_apply_coe,RingHom.mapMatrix_apply]
  rw [dilation_inv_matrix]
  simp [dilation,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.map_apply,Fin.sum_univ_two]
  ring

theorem sqrt_width_one_le : 1 ≤ Real.sqrt (width q σ : ℝ) := by
  have hw : (1 : ℝ) ≤ width q σ := by exact_mod_cast width_pos q σ
  have hp := sqrt_width_pos q σ
  have hs := Real.sq_sqrt (show 0 ≤ (width q σ : ℝ) by positivity)
  nlinarith

theorem lower_left_eq_zero_iff : normalized q σ τ γ 1 0 = 0 ↔ (τ⁻¹ * γ * σ) 1 0 = 0 := by
  rw [lower_left]
  simp [(sqrt_width_pos q τ).ne',(sqrt_width_pos q σ).ne']

theorem one_le_abs_lower_left (hc : (τ⁻¹ * γ * σ) 1 0 ≠ 0) :
    1 ≤ |normalized q σ τ γ 1 0| := by
  have hi : (1 : ℝ) ≤ |((τ⁻¹ * γ * σ) 1 0 : ℝ)| := by
    have h : (0 : ℤ) < |(τ⁻¹ * γ * σ) 1 0| := abs_pos.mpr hc
    exact_mod_cast h
  rw [lower_left,abs_mul,abs_mul,abs_of_pos (sqrt_width_pos q τ),abs_of_pos (sqrt_width_pos q σ)]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (sqrt_width_one_le q τ) (sqrt_width_one_le q σ)) hi

/-- Hyperbolic height inversion from a nonzero normalized integral lower-left entry. -/
theorem im_le_inverse (g : GL (Fin 2) ℝ) (hg : g.det = 1) (hc : 1 ≤ |g 1 0|)
    (z : UpperHalfPlane) : (g • z).im ≤ 1 / z.im := by
  have hc2 : 1 ≤ (g 1 0)^2 := by nlinarith [sq_abs (g 1 0)]
  have hden := UpperHalfPlane.c_mul_im_sq_le_normSq_denom g z
  have hz2 : z.im^2 ≤ Complex.normSq (UpperHalfPlane.denom g z) := by
    have := mul_le_mul_of_nonneg_right hc2 (sq_nonneg z.im)
    nlinarith
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  have hd : g.det.val = 1 := congrArg Units.val hg
  rw [hd,abs_one,one_mul]
  calc
    z.im / Complex.normSq (UpperHalfPlane.denom g z) ≤ z.im / z.im^2 :=
      div_le_div_of_nonneg_left z.im_pos.le (sq_pos_of_pos z.im_pos) hz2
    _ = 1 / z.im := by field_simp

theorem high_im_forces_zero {Y : ℝ} (hY : 1 ≤ Y) (z : UpperHalfPlane)
    (hz : Y < z.im) (hgz : Y < (normalized q σ τ γ • z).im) :
    (τ⁻¹ * γ * σ) 1 0 = 0 := by
  by_contra hc
  have hh := im_le_inverse (normalized q σ τ γ) (normalized_det q σ τ γ)
    (one_le_abs_lower_left q σ τ γ hc) z
  have hi : 1 / z.im < 1 := (div_lt_one z.im_pos).mpr (hY.trans_lt hz)
  linarith

end DirichletWeylBound.CuspConjugate
