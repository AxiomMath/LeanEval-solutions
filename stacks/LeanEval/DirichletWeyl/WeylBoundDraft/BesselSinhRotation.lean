module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKOrderDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped Topology
namespace DirichletWeylBound.BesselSinhRotation
open BesselKOrderDecay VerticalContour

lemma rotated_strip_bound {τ x θ : ℝ} (hx : 0<x) (hθ : 0≤θ) (hθ' : θ<Real.pi/2)
    {c : ℝ} (hc : c ∈ Icc (-θ) 0) (u : ℝ) :
    ‖rotatedKernel τ x ((c : ℂ)+(u : ℂ)*I)‖≤Real.exp (|τ| *θ)*stripGaussian (x*Real.cos θ) u := by
  have htc : τ*c≤|τ| *θ := by
    calc
      _ ≤ |τ*c| := le_abs_self _
      _ = |τ| *|c| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos hc.2]; linarith [hc.1]) (abs_nonneg τ)
  have hcos := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cos_strip_le hθ hθ' hc) hx.le) (Real.cosh_pos u).le
  rw [norm_rotatedKernel]
  calc
    _ ≤ Real.exp (|τ| *θ)*Real.exp (-(x*Real.cos θ)*Real.cosh u) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_bound (mul_nonneg hx.le (cos_pos hθ hθ').le) u) (Real.exp_pos _).le

/-- Actual K contour rotation for both signs of the spectral order. -/
lemma K_eq_shifted_line (τ : ℝ) {x θ : ℝ} (hx : 0<x) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) :
    BesselK.K (I*(τ : ℂ)) x=(1/2 : ℂ)*verticalIntegral (rotatedKernel τ x) (-θ) := by
  have ha : 0<x*Real.cos θ := mul_pos hx (cos_pos hθ hθ')
  have ht := (stripGaussian_tendsto ha).const_mul (Real.exp (|τ| *θ))
  have hc := vertical_integral_eq_of_majorant (rotatedKernel τ x) (-θ) 0
    (differentiable_rotatedKernel τ x).differentiableOn
    (fun u => Real.exp (|τ| *θ)*stripGaussian (x*Real.cos θ) u)
    ((integrable_stripGaussian ha).const_mul _)
    (fun c hc u => rotated_strip_bound hx hθ hθ' (by simpa only [uIcc_of_le (show -θ≤0 by linarith)] using hc) u)
    (by simpa using ht.mono_left atTop_le_cocompact) (by simpa using ht.mono_left atBot_le_cocompact)
  rw [hc]
  unfold BesselK.K verticalIntegral
  simp only [ofReal_zero,rotatedKernel_zero]

/-- Exponentially damped full phase on the rotated contour. -/
def phase (θ x τ u : ℝ) : ℂ :=
  Complex.exp ((-x*Real.cos θ*Real.cosh u : ℝ)+I*(τ*u-x*Real.sin θ*Real.sinh u : ℝ))

lemma norm_phase (θ x τ u : ℝ) : ‖phase θ x τ u‖=Real.exp (-x*Real.cos θ*Real.cosh u) := by
  rw [phase,Complex.norm_exp]
  congr 1
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]

lemma continuous_phase (θ x τ : ℝ) : Continuous (phase θ x τ) := by unfold phase; fun_prop

lemma integrable_phase {θ x : ℝ} (hx : 0<x) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) (τ : ℝ) :
    Integrable (phase θ x τ) := by
  apply (integrable_zero_kernel (mul_pos hx (cos_pos hθ hθ'))).mono' (continuous_phase θ x τ).aestronglyMeasurable
  exact Eventually.of_forall (fun u => by rw [norm_phase]; ring_nf; rfl)

lemma rotated_eq_phase (τ x θ u : ℝ) :
    rotatedKernel τ x (((-θ : ℝ) : ℂ)+(u : ℂ)*I)=
      (Real.exp (-τ*θ) : ℂ)*phase θ x τ u := by
  rw [rotatedKernel,phase,Complex.ofReal_exp,←Complex.exp_add,Complex.cos_add_mul_I]
  simp only [ofReal_neg,Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cosh,←Complex.ofReal_sinh,
    ←Complex.ofReal_cos,←Complex.ofReal_sin]
  congr 1
  push_cast
  ring

lemma integral_phase (τ : ℝ) {x θ : ℝ} (hx : 0<x) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) :
    (∫ u : ℝ, phase θ x τ u)=2*(Real.exp (τ*θ) : ℂ)*BesselK.K (I*(τ : ℂ)) x := by
  rw [K_eq_shifted_line τ hx hθ hθ',verticalIntegral]
  simp_rw [rotated_eq_phase]
  rw [integral_const_mul]
  have he : (Real.exp (τ*θ) : ℂ)*(Real.exp (-τ*θ) : ℂ)=1 := by
    rw [←Complex.ofReal_mul,←Real.exp_add]
    simp
  calc
    _ = ((Real.exp (τ*θ) : ℂ)*(Real.exp (-τ*θ) : ℂ))*(∫ u : ℝ, phase θ x τ u) := by rw [he,one_mul]
    _ = _ := by ring

end DirichletWeylBound.BesselSinhRotation
