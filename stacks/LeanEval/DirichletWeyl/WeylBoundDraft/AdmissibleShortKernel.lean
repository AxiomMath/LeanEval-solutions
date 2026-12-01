module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortBesselPolynomial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortKernel
open Complex Set MeasureTheory Filter LowPlusBessel ShortBesselPolynomial CenteredExponentialMoments
open scoped Topology

/-- PLUS J kernel or damped-I kernel for the new admissible short test. -/
def kernel (b : Bool) (T Δ x t : ℝ) : ℂ :=
  bessel b (I*(2*t:ℝ)) x/(Real.cosh (Real.pi*t):ℂ)*(t:ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)

/-- The half-order quotient is regularized before shifting the contour. -/
def rotated (b : Bool) (T Δ x : ℝ) (w : ℂ) : ℂ :=
  bessel b (2*w) x*(-I*w)*SpectralTest.shortTest T Δ (-I*w)*canceledRatio w/((T:ℂ)^2+1/4)

lemma rotated_eq (b : Bool) (T Δ x : ℝ) {w : ℂ} (h1 : 1/2+w≠0) (h2 : 1/2-w≠0) :
    rotated b T Δ x w=bessel b (I*(2*(-I*w))) x/Complex.cosh ((Real.pi:ℂ)*(-I*w))*(-I*w)*
      AdmissibleShortTest.test T Δ (-I*w) := by
  have hi : I*(2*(-I*w))=2*w := by ring_nf;simp
  have hc : Complex.cosh ((Real.pi:ℂ)*(-I*w))=Complex.cos ((Real.pi:ℂ)*w) := by
    rw [show (Real.pi:ℂ)*(-I*w)=-((Real.pi:ℂ)*w)*I by ring,Complex.cosh_mul_I,Complex.cos_neg]
  rw [hi,hc,rotated,canceledRatio_eq h1 h2,AdmissibleShortTest.test]
  have hp : (-I*w)^2+1/4=1/4-w^2 := by ring_nf;simp [sub_eq_add_neg]
  rw [hp]
  ring

lemma rotated_zero (b : Bool) (T Δ x u : ℝ) :
    rotated b T Δ x ((0:ℂ)+(u:ℂ)*I)=kernel b T Δ x u := by
  have h1 : 1/2+((0:ℂ)+(u:ℂ)*I)≠0 := by intro h;have h':=congrArg Complex.re h;norm_num at h'
  have h2 : 1/2-((0:ℂ)+(u:ℂ)*I)≠0 := by intro h;have h':=congrArg Complex.re h;norm_num at h'
  rw [rotated_eq b T Δ x h1 h2]
  have he : -I*((0:ℂ)+(u:ℂ)*I)=(u:ℂ) := by ring_nf;simp
  rw [he]
  simp only [kernel,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cosh]

lemma differentiableOn_rotated (b : Bool) {T Δ x : ℝ} (hΔ : 1≤Δ) (hx : 0<x) :
    DifferentiableOn ℂ (rotated b T Δ x) {w : ℂ | w.re∈Icc (0:ℝ) (3/4)} := by
  intro w hw
  have hb := (differentiableAt_bessel b (ν:=2*w) (by norm_num;linarith [hw.1]) hx).comp w
    (show DifferentiableAt ℂ (fun z : ℂ => 2*z) w by fun_prop)
  have hq := differentiableAt_canceledRatio (w:=w) (by rw [abs_of_nonneg hw.1];linarith [hw.2])
  have hs : DifferentiableAt ℂ (fun w : ℂ => SpectralTest.shortTest T Δ (-I*w)) w := by
    have hz : |(-I*w).im|<1 := by
      simp only [neg_mul,neg_im,mul_im,I_re,I_im,zero_mul,one_mul,zero_add,abs_neg]
      rw [abs_of_nonneg hw.1]
      linarith [hw.2]
    exact ((SpectralTest.holomorphic_shortTest hΔ T).differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hz)).comp w (by fun_prop)
  exact ((((hb.mul (by fun_prop)).mul hs).mul hq).div_const _).differentiableWithinAt

lemma norm_old_rotated {Δ c : ℝ} (hΔ : 1≤Δ) (T : ℝ) (hc : c∈Icc (0:ℝ) (3/4)) (u : ℝ) :
    ‖SpectralTest.shortTest T Δ (-I*((c:ℂ)+(u:ℂ)*I))‖≤(2/Real.cos 1)*paired T Δ 0 u := by
  have hz : |(-I*((c:ℂ)+(u:ℂ)*I)).im|≤1 := by
    simp only [neg_mul,neg_im,mul_im,I_re,I_im,add_re,add_im,ofReal_re,ofReal_im,mul_re,
      mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero,abs_neg]
    rw [abs_of_nonneg hc.1]
    linarith [hc.2]
  have h := ShortTestBounds.norm_shortTest_strip hΔ T hz
  simpa only [mul_re,neg_re,neg_im,I_re,I_im,add_re,add_im,ofReal_re,ofReal_im,mul_im,
    mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero,neg_zero,neg_neg,neg_one_mul,zero_sub,
    paired,packet,pow_zero,mul_one,sub_neg_eq_add] using h

/-- Genuine polynomial-times-sech strip bound; no Gaussian envelope is used. -/
theorem exists_rotated_bound : ∃C : ℝ,0<C ∧ ∀(b : Bool)(T Δ c u x : ℝ),1≤Δ →
    c∈Icc (0:ℝ) (3/4) → 0<x →
    ‖rotated b T Δ x ((c:ℂ)+(u:ℂ)*I)‖≤C*x^(2*c)/(T^2+1/4)*paired T Δ 5 u := by
  obtain ⟨C,hC,hb⟩ := exists_canceled_bessel_bound
  refine ⟨C*(2/Real.cos 1),by have := ShortTestBounds.cos_one_pos;positivity,?_⟩
  intro b T Δ c u x hΔ hc hx
  have hJ := hb b c u x hc hx
  have hS := norm_old_rotated hΔ T hc u
  have hd : ‖(T:ℂ)^2+1/4‖=T^2+1/4 := by
    have he : (T:ℂ)^2+1/4=Complex.ofReal (T^2+1/4) := by push_cast;rfl
    rw [he];exact Complex.norm_of_nonneg (by positivity)
  rw [rotated,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,norm_I,one_mul,hd]
  calc
    _ = ((‖bessel b (2*((c:ℂ)+(u:ℂ)*I)) x‖*‖(c:ℂ)+(u:ℂ)*I‖*
      ‖canceledRatio ((c:ℂ)+(u:ℂ)*I)‖)*‖SpectralTest.shortTest T Δ (-I*((c:ℂ)+(u:ℂ)*I))‖)/(T^2+1/4) := by ring
    _ ≤ (C*x^(2*c)*(1+|u|)^5)*((2/Real.cos 1)*paired T Δ 0 u)/(T^2+1/4) := by gcongr
    _ = _ := by unfold paired packet;simp only [pow_zero,mul_one];ring

end DirichletWeylBound.AdmissibleShortKernel
