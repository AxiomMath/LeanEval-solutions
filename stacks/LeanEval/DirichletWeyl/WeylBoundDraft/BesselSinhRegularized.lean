module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSinhRotation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped Topology
namespace DirichletWeylBound.BesselSinhRegularized
open BesselSinhRotation

def kernel (θ x τ u : ℝ) : ℝ :=
  Real.exp (-x*Real.cos θ*Real.cosh u)*Real.cos (x*Real.sin θ*Real.sinh u)*Real.cos (τ*u)

def regularized (θ x τ : ℝ) : ℂ := ∫ u in Ioi (0 : ℝ), (kernel θ x τ u : ℂ)

lemma integrable_kernel {θ x : ℝ} (hx : 0<x) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) (τ : ℝ) :
    Integrable (kernel θ x τ) := by
  apply (BesselKOrderDecay.integrable_zero_kernel (mul_pos hx (BesselKOrderDecay.cos_pos hθ hθ'))).mono'
    (by unfold kernel; fun_prop : Continuous (kernel θ x τ)).aestronglyMeasurable
  filter_upwards [] with u
  rw [kernel,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-x*Real.cos θ*Real.cosh u)*1*1 := by gcongr <;> exact Real.abs_cos_le_one _
    _ = _ := by simp only [mul_one]; congr 1; ring

lemma phase_re (θ x τ u : ℝ) :
    (phase θ x τ u).re=Real.exp (-x*Real.cos θ*Real.cosh u)*Real.cos (τ*u-x*Real.sin θ*Real.sinh u) := by
  rw [phase,Complex.exp_re]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero]

lemma kernel_eq_phase_re (θ x τ u : ℝ) :
    kernel θ x τ u=(1/2 : ℝ)*((phase θ x τ u).re+(phase θ x (-τ) u).re) := by
  rw [kernel,phase_re,phase_re,
    show -τ*u-x*Real.sin θ*Real.sinh u=-(τ*u+x*Real.sin θ*Real.sinh u) by ring,
    Real.cos_neg,Real.cos_add,Real.cos_sub]
  ring

lemma integral_kernel (τ : ℝ) {x θ : ℝ} (hx : 0<x) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) :
    (∫ u : ℝ, kernel θ x τ u)=2*Real.cosh (τ*θ)*(BesselK.K (I*(τ : ℂ)) x).re := by
  have hp := integrable_phase hx hθ hθ' τ
  have hm := integrable_phase hx hθ hθ' (-τ)
  have hpr : Integrable (fun u => (phase θ x τ u).re) := hp.re
  have hmr : Integrable (fun u => (phase θ x (-τ) u).re) := hm.re
  have hpi := integral_re hp
  have hmi := integral_re hm
  change (∫ u : ℝ, (phase θ x τ u).re)=(∫ u : ℝ, phase θ x τ u).re at hpi
  change (∫ u : ℝ, (phase θ x (-τ) u).re)=(∫ u : ℝ, phase θ x (-τ) u).re at hmi
  simp_rw [kernel_eq_phase_re]
  rw [integral_const_mul,integral_add hpr hmr,hpi,hmi,
    integral_phase τ hx hθ hθ',integral_phase (-τ) hx hθ hθ']
  rw [show I*((-τ : ℝ) : ℂ)=-(I*(τ : ℂ)) by push_cast; ring,BesselK.K_neg_order]
  have h2r : (2 : ℂ).re=(2 : ℝ) := by norm_num
  have h2i : (2 : ℂ).im=(0 : ℝ) := by norm_num
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,h2r,h2i,mul_zero,zero_mul,add_zero,sub_zero]
  rw [Real.cosh_eq,neg_mul]
  ring

lemma kernel_even (θ x τ u : ℝ) : kernel θ x τ (-u)=kernel θ x τ u := by
  simp only [kernel,Real.cosh_neg,Real.sinh_neg,mul_neg,Real.cos_neg]

/-- Exact scalar contour-regularized sinh representation, with the half-axis normalization. -/
theorem regularized_eq (τ : ℝ) {x θ : ℝ} (hx : 0<x) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) :
    regularized θ x τ=(Real.cosh (τ*θ) : ℂ)*BesselK.K (I*(τ : ℂ)) x := by
  have hi := integrable_kernel hx hθ hθ' τ
  have h := integral_comp_neg_Ioi 0 (kernel θ x τ)
  simp only [neg_zero] at h
  rw [show (fun u => kernel θ x τ (-u))=kernel θ x τ from funext (kernel_even θ x τ)] at h
  have ha := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [←h,integral_kernel τ hx hθ hθ'] at ha
  have hh : (∫ u in Ioi (0 : ℝ), kernel θ x τ u)=Real.cosh (τ*θ)*(BesselK.K (I*(τ : ℂ)) x).re := by linarith
  rw [regularized,integral_complex_ofReal,hh,Complex.ofReal_mul]
  congr 1
  exact Complex.ext (by simp) (by simp [BesselK.K_imaginary_order_im])

/-- The scalar integral is interpreted through this genuine rotation-Abel limit. -/
theorem tendsto_regularized (τ : ℝ) {x : ℝ} (hx : 0<x) :
    Tendsto (fun θ : ℝ => regularized θ x τ) (𝓝[<] (Real.pi/2))
      (𝓝 ((Real.cosh (τ*(Real.pi/2)) : ℂ)*BesselK.K (I*(τ : ℂ)) x)) := by
  have he : ∀ᶠ θ in 𝓝[<] (Real.pi/2), regularized θ x τ=
      (Real.cosh (τ*θ) : ℂ)*BesselK.K (I*(τ : ℂ)) x := by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by positivity : (0 : ℝ)<Real.pi/2)).filter_mono nhdsWithin_le_nhds] with θ hθ hθ0
    exact regularized_eq τ hx hθ0.le hθ
  have hc : Continuous (fun θ : ℝ => (Real.cosh (τ*θ) : ℂ)*BesselK.K (I*(τ : ℂ)) x) := by fun_prop
  apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he] with θ hθ
  exact hθ.symm

end DirichletWeylBound.BesselSinhRegularized
