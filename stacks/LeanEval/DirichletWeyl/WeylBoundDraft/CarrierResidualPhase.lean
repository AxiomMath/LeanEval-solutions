module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshResidualPhase

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real
open scoped ContDiff
namespace DirichletWeylBound.CarrierResidualPhase

/-- The physical residual phase together with the original spectral carrier. -/
def phase (σ ξ b v : ℝ) : ℝ := 2*Real.pi*σ*ξ*CoshResidualPhase.shape v-2*b*v

def slope (σ ξ b v : ℝ) : ℝ := 4*Real.pi*σ*ξ*Real.sinh v/(Real.cosh v)^3-2*b

def osc (σ ξ b v : ℝ) : ℂ := Complex.exp (I*(phase σ ξ b v : ℂ))

lemma smooth_phase (σ ξ b : ℝ) : ContDiff ℝ ∞ (phase σ ξ b) := by
  exact (contDiff_const.mul CoshResidualPhase.contDiff_shape).sub (by fun_prop)

lemma hasDerivAt_phase (σ ξ b v : ℝ) : HasDerivAt (phase σ ξ b) (slope σ ξ b v) v := by
  have h := ((CoshResidualPhase.hasDerivAt_shape v).const_mul (2*Real.pi*σ*ξ)).sub
    ((hasDerivAt_id v).const_mul (2*b))
  refine h.congr_deriv ?_
  unfold slope
  ring

lemma deriv_phase (σ ξ b v : ℝ) : deriv (phase σ ξ b) v=slope σ ξ b v :=
  (hasDerivAt_phase σ ξ b v).deriv

lemma smooth_slope (σ ξ b : ℝ) : ContDiff ℝ ∞ (slope σ ξ b) := by
  unfold slope
  exact ((contDiff_const.mul Real.contDiff_sinh).div (Real.contDiff_cosh.pow 3)
    (fun v => pow_ne_zero 3 (Real.cosh_pos v).ne')).sub contDiff_const

lemma norm_osc (σ ξ b v : ℝ) : ‖osc σ ξ b v‖=1 := Complex.norm_exp_I_mul_ofReal _

lemma continuous_osc (σ ξ b : ℝ) : Continuous (osc σ ξ b) := by
  unfold osc
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (smooth_phase σ ξ b).continuous))

/-- The exact curvature; its sign can be controlled on a fixed small physical radius. -/
lemma hasDerivAt_slope (σ ξ b v : ℝ) :
    HasDerivAt (slope σ ξ b)
      (4*Real.pi*σ*ξ*((Real.cosh v)^2-3*(Real.sinh v)^2)/(Real.cosh v)^4) v := by
  have h := (((Real.hasDerivAt_sinh v).const_mul (4*Real.pi*σ*ξ)).div
    ((Real.hasDerivAt_cosh v).pow 3) (pow_ne_zero 3 (Real.cosh_pos v).ne')).sub_const (2*b)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply]
  field_simp [(Real.cosh_pos v).ne']

end DirichletWeylBound.CarrierResidualPhase
