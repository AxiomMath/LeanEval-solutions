module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaProbabilityKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshBetaIntegral
public import Mathlib.Analysis.Fourier.Inversion

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaProbabilityFourier
open Complex MeasureTheory Set
open scoped FourierTransform

/-- The actual hyperbolic function whose Fourier transform is a rescaled Gamma kernel. -/
def coshKernel (e u : ℝ) : ℂ := (Real.cosh u:ℂ)^(-(2*(e:ℂ)))

lemma integrable_cosh {e : ℝ} (he : 0<e) : Integrable (coshKernel e) := by
  have h := CoshBetaIntegral.integrable (s := 2*(e:ℂ)) (a := 0) (by simpa using (by linarith : 0<2*e))
  convert h using 1
  ext u
  simp [coshKernel,CoshBetaKernel.kernel]

lemma continuous_cosh (e : ℝ) : Continuous (coshKernel e) := by
  unfold coshKernel
  simp_rw [CoshBetaKernel.cpow_positive (Real.cosh_pos _)]
  exact ((Complex.continuous_ofReal.comp (Real.continuous_cosh.log (fun u => (Real.cosh_pos u).ne'))).mul_const _).cexp

lemma fourier_cosh {e : ℝ} (he : 0<e) (w : ℝ) :
    𝓕 (coshKernel e) w=(Real.pi:ℂ)*(GammaProbabilityKernel.kappa e (Real.pi*w):ℂ) := by
  rw [Real.fourier_eq']
  have hi : (∫u:ℝ,Complex.exp ((↑(-2*Real.pi*inner ℝ u w):ℂ)*I) • coshKernel e u)=
      ∫u:ℝ,CoshBetaKernel.kernel (2*(e:ℂ)) (-2*Real.pi*w*I) u := by
    congr 1
    funext u
    simp only [coshKernel,CoshBetaKernel.kernel,smul_eq_mul]
    congr 2
    simp only [RCLike.inner_apply,conj_trivial]
    push_cast
    ring
  rw [hi,CoshBetaIntegral.integral (by simpa using (by linarith : 0<2*e))]
  have hp : (2*(e:ℂ)+(-2*Real.pi*w*I))/2=(e:ℂ)-I*(Real.pi*w) := by ring
  have hm : (2*(e:ℂ)-(-2*Real.pi*w*I))/2=(e:ℂ)+I*(Real.pi*w) := by ring
  rw [hp,hm]
  have hg := GammaProbabilityKernel.gamma_product e (Real.pi*w)
  push_cast at hg
  rw [mul_assoc,mul_comm (Gamma ((e:ℂ)-I*(Real.pi*w))) _,hg]
  have hpow : (2:ℂ)^(2*(e:ℂ)-1)=(2:ℂ)^(2*(e:ℂ))/2 := by
    rw [Complex.cpow_sub _ _ (by norm_num : (2:ℂ)≠0),Complex.cpow_one]
  rw [hpow,show 2*(e:ℂ)=((2*e:ℝ):ℂ) by push_cast; rfl,Complex.Gamma_ofReal]
  unfold GammaProbabilityKernel.kappa GammaProbabilityKernel.coefficient
  push_cast
  rw [Complex.ofReal_cpow (by norm_num : (0:ℝ)≤2)]
  norm_num only [Complex.ofReal_ofNat,Complex.ofReal_mul]
  field_simp

lemma integrable_fourier {e : ℝ} (he : 0<e) : Integrable (𝓕 (coshKernel e)) := by
  have h := ((GammaProbabilityKernel.integrable he).ofReal.comp_mul_left' Real.pi_ne_zero).const_mul (Real.pi:ℂ)
  exact h.congr (Filter.Eventually.of_forall (fun w => (fourier_cosh he w).symm))

end DirichletWeylBound.GammaProbabilityFourier
