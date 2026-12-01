module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FourierLogLaplacian
open Complex FourierTransform LineDeriv
open scoped FourierTransform

/-- Actual one-dimensional derivative on the Schwartz space. -/
@[expose] def D (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ := lineDerivOp (1:ℝ) f

lemma D_apply (f : SchwartzMap ℝ ℂ) (r : ℝ) : D f r=deriv f r := by
  rw [D,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rfl

/-- The scalar operator obtained from the genuine logarithmic vertical Laplacian. -/
@[expose] def lap (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ := -D (D f)+(1/4:ℂ) • f

lemma lap_apply (f : SchwartzMap ℝ ℂ) (r : ℝ) :
    lap f r = -deriv (deriv f) r+(1/4:ℂ)*f r := by
  have hD : (D f : ℝ → ℂ)=deriv f := funext (D_apply f)
  simp only [lap,add_apply,neg_apply,smul_apply,
    D_apply,hD,smul_eq_mul]

lemma fourier_D (f : SchwartzMap ℝ ℂ) (t : ℝ) :
    (𝓕 (D f)) t=(2*(Real.pi:ℂ)*I)*(t:ℂ)*(𝓕 f) t := by
  rw [D,SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun x : ℝ => inner ℝ x (1:ℝ)).HasTemperateGrowth := by fun_prop
  simp only [smul_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [RCLike.inner_apply,conj_trivial,one_mul,Complex.real_smul,smul_eq_mul]
  ring

/-- Exact spectral multiplier for Mathlib's exp(-2*pi*i*t*r) Fourier convention. -/
theorem fourier_lap (f : SchwartzMap ℝ ℂ) (t : ℝ) :
    (𝓕 (lap f)) t = ((1/4:ℂ)+(2*(Real.pi:ℂ)*(t:ℂ))^2)*(𝓕 f) t := by
  have he : 𝓕 (lap f) = -(𝓕 (D (D f)))+(1/4:ℂ) • (𝓕 f) := by
    exact (SchwartzMap.fourierTransformCLM ℂ).map_add _ _ |>.trans (by
      simp only [map_neg,map_smul,SchwartzMap.fourierTransformCLM_apply])
  rw [he]
  simp only [add_apply,neg_apply,smul_apply,smul_eq_mul,fourier_D]
  calc
    _ = (1/4:ℂ)*(𝓕 f) t-4*(Real.pi:ℂ)^2*(t:ℂ)^2*I^2*(𝓕 f) t := by ring
    _ = _ := by rw [I_sq]; ring

end DirichletWeylBound.FourierLogLaplacian
