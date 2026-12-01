module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianMellinKernel
open Complex

/-- The exact Gaussian convolution kernel for the angular Laplace transform. -/
def kernel (ε v : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((s-1/2-Complex.I*v)^2/((4*ε:ℝ):ℂ))

def normal (ε : ℝ) : ℝ := Real.sqrt (Real.pi/ε)/(2*Real.pi)

lemma normal_pos {ε : ℝ} (hε : 0<ε) : 0<normal ε := by unfold normal;positivity

lemma norm_kernel {ε : ℝ} (hε : 0<ε) (v : ℝ) (s : ℂ) :
    ‖kernel ε v s‖=Real.exp (((s.re-1/2)^2-(s.im-v)^2)/(4*ε)) := by
  rw [kernel,Complex.norm_exp]
  congr 1
  simp [Complex.div_re,Complex.normSq_ofReal,Complex.mul_re,Complex.mul_im,pow_two]
  field_simp

lemma continuous_kernel (ε : ℝ) : Continuous (fun p : ℝ × ℂ=>kernel ε p.1 p.2) := by
  unfold kernel
  fun_prop

lemma differentiable_kernel (ε v : ℝ) : Differentiable ℂ (kernel ε v) := by
  unfold kernel
  fun_prop

/-- Compact spectral support gives a genuine Gaussian majorant throughout any fixed real strip. -/
lemma strip_bound {ε R B v : ℝ} (hε : 0<ε) (hR : 0≤R) (hB : 0≤B)
    (hv : |v|≤R) {s : ℂ} (hs : |s.re-1/2|≤B) :
    ‖kernel ε v s‖≤Real.exp ((B^2+R^2)/(4*ε))*Real.exp (-s.im^2/(8*ε)) := by
  rw [norm_kernel hε,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : (s.re-1/2)^2≤B^2 := by nlinarith [sq_abs (s.re-1/2),abs_nonneg (s.re-1/2)]
  have hv2 : v^2≤R^2 := by nlinarith [sq_abs v,abs_nonneg v]
  have hd : s.im^2/2-v^2≤(s.im-v)^2 := by nlinarith [sq_nonneg (s.im-2*v)]
  have hdpos : 0<8*ε := by positivity
  apply (mul_le_mul_iff_right₀ hdpos).mp
  field_simp
  nlinarith

end DirichletWeylBound.GaussianMellinKernel
