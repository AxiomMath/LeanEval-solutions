module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKSinhBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpatialKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselKCoshBound
open Complex

lemma cosh_le_one_add_abs_sinh (u : ℝ) : Real.cosh u ≤ 1+|Real.sinh u| := by
  nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u, abs_nonneg (Real.sinh u),
    sq_abs (Real.sinh u)]

/-- A bounded spectral multiplier on the full real line, including order zero. -/
theorem norm_K_cosh_le (t : ℝ) {x : ℝ} (hx : 0<x) :
    ‖BesselK.K (I*(2*t:ℝ)) x*(Real.cosh (Real.pi*t):ℂ)‖ ≤
      ‖BesselK.K 0 x‖+Real.pi*Real.exp x := by
  have hb := BesselKSinhBound.norm_K_sinh_le t hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hb
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
  calc
    _ ≤ ‖BesselK.K (I*(2*t:ℝ)) x‖*(1+|Real.sinh (Real.pi*t)|) := by
      exact mul_le_mul_of_nonneg_left (cosh_le_one_add_abs_sinh _) (norm_nonneg _)
    _ ≤ _ := by nlinarith [KLSpatialKernel.norm_K_le_zero (2*t) hx]

end DirichletWeylBound.BesselKCoshBound
