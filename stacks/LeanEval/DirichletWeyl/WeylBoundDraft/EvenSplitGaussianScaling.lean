module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianConstantConcentration

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EvenSplitGaussianScaling
open MeasureTheory Set Complex

def weight (v s : ℝ) : ℝ := Real.exp (-(2*Real.pi*v)*(1+2*s^2))

lemma weight_scaled {c : ℝ} (hc : 0<c) (x : ℝ) :
    weight (1/(4*Real.pi*c^2)) (c*x)=
      Real.exp (-(1/(2*c^2)))*Real.exp (-x^2) := by
  have harg : -(2*Real.pi*(1/(4*Real.pi*c^2)))*(1+2*(c*x)^2)=
      -(1/(2*c^2))+-x^2 := by
    have hp := Real.pi_pos.ne'
    field_simp
    ring
  rw [weight,harg,Real.exp_add]

/-- The exact c-scaled Gaussian transform of the actual diagonal orbit weight. -/
lemma integral_scaled (f : ℝ→ℂ) {c : ℝ} (hc : 0<c) :
    ((c⁻¹*Real.exp (1/(2*c^2)):ℝ):ℂ)*
      (∫s : ℝ,(weight (1/(4*Real.pi*c^2)) s:ℂ)*f s)=
      ∫x : ℝ,(Real.exp (-x^2):ℂ)*f (c*x) := by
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
  simp only [Complex.ofReal_mul,Complex.ofReal_inv]
  field_simp
  linear_combination f (c*x)*heC

open Filter
open scoped Topology

/-- Exact zeroth-order normalization of the original even Gaussian weight. -/
theorem tendsto {f : ℝ→ℂ} (hf : Continuous f) {C B : ℝ}
    (hC : 0≤C) (hB : 0≤B) (hb : ∀x,‖f x‖≤C*Real.exp (B*|x|)) :
    Tendsto (fun c : ℝ=>((c⁻¹*Real.exp (1/(2*c^2)):ℝ):ℂ)*
      ∫s : ℝ,(weight (1/(4*Real.pi*c^2)) s:ℂ)*f s) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.pi:ℂ)*f 0)) := by
  apply (GaussianConstantConcentration.tendsto hf hC hB hb).congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (integral_scaled f hc).symm

end DirichletWeylBound.EvenSplitGaussianScaling
