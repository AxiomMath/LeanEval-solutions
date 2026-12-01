module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseGeometry
public import Mathlib.Analysis.Fourier.FourierTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory
open scoped FourierTransform RealInnerProductSpace
namespace DirichletWeylBound.TriplePhaseFourierBounds
open TriplePhaseGeometry

def kernel (ξ x : Vector) : ℂ := exp (((-2*Real.pi*⟪x,ξ⟫ : ℝ) : ℂ)*I)

lemma continuous_kernel (ξ : Vector) : Continuous (kernel ξ) := by unfold kernel; fun_prop
lemma norm_kernel (ξ x : Vector) : ‖kernel ξ x‖=1 := by
  simpa only [kernel,mul_comm] using Complex.norm_exp_I_mul_ofReal (-2*Real.pi*⟪x,ξ⟫)

lemma integrable_kernel_mul {a : Vector → ℂ} (ha : Continuous a) (hs : HasCompactSupport a) (ξ : Vector) :
    Integrable (fun x => kernel ξ x*a x) :=
  ((continuous_kernel ξ).mul ha).integrable_of_hasCompactSupport hs.mul_left

lemma fourier_eq (a : Vector → ℂ) (ξ : Vector) : 𝓕 a ξ=∫ x : Vector, kernel ξ x*a x := by
  simp only [Real.fourier_eq',smul_eq_mul,kernel]

lemma fourier_sub {a b : Vector → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hsa : HasCompactSupport a) (hsb : HasCompactSupport b) (ξ : Vector) :
    𝓕 (fun x => a x-b x) ξ=𝓕 a ξ-𝓕 b ξ := by
  simp only [fourier_eq,mul_sub]
  exact integral_sub (integrable_kernel_mul ha hsa ξ) (integrable_kernel_mul hb hsb ξ)

lemma fourier_add {a b : Vector → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hsa : HasCompactSupport a) (hsb : HasCompactSupport b) (ξ : Vector) :
    𝓕 (fun x => a x+b x) ξ=𝓕 a ξ+𝓕 b ξ := by
  simp only [fourier_eq,mul_add]
  exact integral_add (integrable_kernel_mul ha hsa ξ) (integrable_kernel_mul hb hsb ξ)

/-- Uniform in frequency; the remainder is the actual spatial L1 norm. -/
theorem norm_fourier_le_L1 (a : Vector → ℂ) (ξ : Vector) : ‖𝓕 a ξ‖≤∫ x : Vector, ‖a x‖ := by
  rw [fourier_eq]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with x
  rw [norm_mul,norm_kernel,one_mul]

end DirichletWeylBound.TriplePhaseFourierBounds
