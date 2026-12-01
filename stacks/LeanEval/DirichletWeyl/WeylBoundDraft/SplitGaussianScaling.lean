module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedSplitPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SplitGaussianScaling
open MeasureTheory Set Complex TernaryThetaRamifiedSplitPeriod

lemma weight_scaled {c : ℝ} (hc : 0<c) (x : ℝ) :
    weight (1/(4*Real.pi*c^2)) (c*x)=
      2*c*x*(Real.exp (-(1/(2*c^2)))*Real.exp (-x^2)) := by
  have harg : -(2*Real.pi*(1/(4*Real.pi*c^2)))*(1+2*(c*x)^2)=
      -(1/(2*c^2))+-x^2 := by
    have hp := Real.pi_pos.ne'
    field_simp
    ring
  rw [weight,harg,Real.exp_add]
  ring

/-- The exact c-scaled Gaussian transform of the actual diagonal orbit weight. -/
lemma integral_scaled (f : ℝ→ℂ) {c : ℝ} (hc : 0<c) :
    (((c⁻¹)^3*Real.exp (1/(2*c^2)):ℝ):ℂ)*
      (∫s : ℝ,(weight (1/(4*Real.pi*c^2)) s:ℂ)*f s)=
      ∫x : ℝ,((2*x*Real.exp (-x^2):ℝ):ℂ)*(f (c*x)/(c:ℂ)) := by
  have H := Measure.integral_comp_mul_left (fun s : ℝ=>(weight (1/(4*Real.pi*c^2)) s:ℂ)*f s) c
  rw [abs_of_pos (inv_pos.mpr hc),Complex.real_smul] at H
  have hcC : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hi : (∫s : ℝ,(weight (1/(4*Real.pi*c^2)) s:ℂ)*f s)=
      (c:ℂ)*(∫x : ℝ,(weight (1/(4*Real.pi*c^2)) (c*x):ℂ)*f (c*x)) := by
    rw [H]
    push_cast
    field_simp [hcC]
  rw [hi,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [weight_scaled hc x]
  have he : Real.exp (1/(2*c^2))*Real.exp (-(1/(2*c^2)))=1 := by
    rw [←Real.exp_add]
    simp
  have heC : (Real.exp (1/(2*c^2)):ℂ)*(Real.exp (-(1/(2*c^2))):ℂ)=1 := by exact_mod_cast he
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_ofNat]
  field_simp
  linear_combination (x:ℂ)*f (c*x)*heC

end DirichletWeylBound.SplitGaussianScaling
