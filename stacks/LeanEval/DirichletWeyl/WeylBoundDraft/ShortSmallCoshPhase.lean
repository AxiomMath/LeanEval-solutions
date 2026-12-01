module

import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralCauchy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real Set Metric
open scoped ContDiff
namespace DirichletWeylBound.ShortSmallCoshPhase

lemma abs_sinh_le {v : ℝ} (hv : |v| ≤ 3) : |Real.sinh v| ≤ Real.cosh 3*|v| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x ∈ Icc (-3 : ℝ) 3) => Real.differentiable_sinh x)
    (fun x (hx : x ∈ Icc (-3 : ℝ) 3) => show ‖deriv Real.sinh x‖ ≤ Real.cosh 3 from by
      rw [Real.deriv_sinh,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
      apply Real.cosh_le_cosh.mpr
      simpa using abs_le.mpr hx)
    (convex_Icc (-3 : ℝ) 3) (x := 0) (y := v) (by norm_num) (abs_le.mp hv)
  simpa only [Real.sinh_zero,sub_zero,Real.norm_eq_abs] using h

lemma cosh_im_eq (z : ℂ) : (Complex.cosh z).im=Real.sinh z.re*Real.sin z.im := by
  simp only [Complex.cosh,Complex.div_ofNat_im,Complex.add_im,Complex.exp_im,
    Complex.neg_re,Complex.neg_im,Real.sin_neg,Real.sinh_eq]
  ring

def phase (x R : ℝ) (z : ℂ) : ℂ := Complex.exp (I*(x : ℂ)*Complex.cosh ((R : ℂ)*z))

lemma analyticAt_phase (x R : ℝ) (z : ℂ) : AnalyticAt ℂ (phase x R) z := by
  unfold phase
  fun_prop

lemma norm_phase_real (x R u : ℝ) : ‖phase x R (u : ℂ)‖=1 := by
  rw [phase,← Complex.ofReal_mul,← Complex.ofReal_cosh,mul_assoc]
  simpa only [Complex.ofReal_mul] using Complex.norm_exp_I_mul_ofReal (x*Real.cosh (R*u))

lemma norm_phase_disk {x R u r : ℝ} (hR : 0≤R) (hR1 : R≤1)
    (hu : |u|≤2) (_hr : 0≤r) (hr1 : r≤1) (hxr : |x| *R^2*r≤1)
    {z : ℂ} (hz : z ∈ closedBall (u : ℂ) r) :
    ‖phase x R z‖ ≤ Real.exp (3*Real.cosh 3) := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hre := (Complex.abs_re_le_norm (z-(u : ℂ))).trans hz
  have him := (Complex.abs_im_le_norm (z-(u : ℂ))).trans hz
  simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero] at hre him
  have hzre : |z.re|≤3 := by
    have h := abs_add_le (z.re-u) u
    rw [sub_add_cancel] at h
    linarith
  have hRre : |R*z.re|≤3 := by rw [abs_mul,abs_of_nonneg hR]; nlinarith [abs_nonneg z.re]
  have hsinh : |Real.sinh (R*z.re)|≤3*Real.cosh 3*R := by
    apply (abs_sinh_le hRre).trans
    rw [abs_mul,abs_of_nonneg hR]
    have hc := (Real.cosh_pos (3 : ℝ)).le
    nlinarith [mul_le_mul_of_nonneg_left hzre (mul_nonneg hc hR)]
  have hsin : |Real.sin (R*z.im)|≤R*r := by
    apply Real.abs_sin_le_abs.trans
    rw [abs_mul,abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left him hR
  rw [phase,Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have he : (I*(x : ℂ)*Complex.cosh ((R : ℂ)*z)).re =
      -x*(Real.sinh (R*z.re)*Real.sin (R*z.im)) := by
    simp [Complex.mul_re,Complex.mul_im,cosh_im_eq]
  rw [he]
  calc
    _ ≤ |-x*(Real.sinh (R*z.re)*Real.sin (R*z.im))| := le_abs_self _
    _ = |x| *(|Real.sinh (R*z.re)| *|Real.sin (R*z.im)|) := by rw [abs_mul,abs_mul,abs_neg]
    _ ≤ |x| *((3*Real.cosh 3*R)*(R*r)) := by gcongr
    _ = (3*Real.cosh 3)*(|x| *R^2*r) := by ring
    _ ≤ (3*Real.cosh 3)*1 := by gcongr
    _ = _ := mul_one _

/-- The small spatial scale enters quadratically in the true cosh phase. -/
theorem norm_iteratedDeriv_phase (n : ℕ) {x R u : ℝ}
    (hR : 0≤R) (hR1 : R≤1) (hu : |u|≤2) :
    ‖iteratedDeriv n (fun v : ℝ => phase x R (v : ℂ)) u‖ ≤
      (n.factorial : ℝ)*Real.exp (3*Real.cosh 3)*(1+|x| *R^2)^n := by
  let K : ℝ := 1+|x| *R^2
  have hK : 1≤K := by dsimp [K]; nlinarith [mul_nonneg (abs_nonneg x) (sq_nonneg R)]
  have hK0 : 0<K := by linarith
  have hr : 0<K⁻¹ := inv_pos.mpr hK0
  have hr1 : K⁻¹≤1 := (inv_le_one₀ hK0).mpr hK
  have hxr : |x| *R^2*K⁻¹≤1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hK0).mpr (by dsimp [K]; linarith)
  have hd : DiffContOnCl ℂ (phase x R) (ball (u : ℂ) K⁻¹) := by
    refine ⟨fun z _ => (analyticAt_phase x R z).differentiableAt.differentiableWithinAt,?_⟩
    exact fun z _ => (analyticAt_phase x R z).continuousAt.continuousWithinAt
  rw [SpectralCauchy.iteratedDeriv_real_eq (fun t => analyticAt_phase x R (t : ℂ))]
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun z hz => norm_phase_disk hR hR1 hu hr.le hr1 hxr (sphere_subset_closedBall hz))).trans_eq
  rw [inv_pow,div_inv_eq_mul]

lemma contDiff_phase (x R : ℝ) : ContDiff ℝ ∞ (fun v : ℝ => phase x R (v : ℂ)) := by
  have h : ContDiff ℂ ∞ (phase x R) := by rw [contDiff_iff_contDiffAt]; exact fun z => (analyticAt_phase x R z).contDiffAt
  exact (h.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

end DirichletWeylBound.ShortSmallCoshPhase
