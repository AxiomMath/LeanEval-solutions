module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CenteredExponentialMoments
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralTest

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace DirichletWeylBound.ShortTestBounds
open CenteredExponentialMoments

lemma cos_one_pos : 0 < Real.cos 1 := Real.cos_pos_of_le_one (by norm_num)

lemma cos_one_le {r : ℝ} (hr : |r| ≤ 1) : Real.cos 1 ≤ Real.cos r := by
  rw [← Real.cos_abs r]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg r) (by linarith [Real.two_le_pi]) hr

lemma norm_one_div_cosh_le {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖1/Complex.cosh z‖ ≤ (2/Real.cos 1)*Real.exp (-|z.re|) := by
  have h : Real.cosh z.re*Real.cos 1 ≤ ‖Complex.cosh z‖ := by
    apply (mul_le_mul_of_nonneg_left (cos_one_le hz) (Real.cosh_pos _).le).trans
    rw [← SpectralTest.cosh_re_eq]
    exact Complex.re_le_norm _
  rw [norm_div,norm_one]
  calc
    _ ≤ 1/(Real.cosh z.re*Real.cos 1) := one_div_le_one_div_of_le (mul_pos (Real.cosh_pos _) cos_one_pos) h
    _ = (1/Real.cos 1)*(1/Real.cosh z.re) := by ring
    _ ≤ (1/Real.cos 1)*(2*Real.exp (-|z.re|)) :=
      mul_le_mul_of_nonneg_left (SpectralTest.inv_cosh_le _) (by have := cos_one_pos; positivity)
    _ = _ := by ring

lemma norm_shortTest_strip {Δ : ℝ} (hΔ : 1 ≤ Δ) (T : ℝ) {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖SpectralTest.shortTest T Δ z‖ ≤ (2/Real.cos 1)*
      (Real.exp (-|(z.re-T)/Δ|)+Real.exp (-|(z.re+T)/Δ|)) := by
  have h₁ := norm_one_div_cosh_le (SpectralTest.shifted_im_le hΔ T hz)
  have h₂ := norm_one_div_cosh_le (SpectralTest.shifted_im_le hΔ (-T) hz)
  simp only [Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re] at h₁
  simp only [Complex.div_ofReal_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_neg,sub_neg_eq_add] at h₂
  unfold SpectralTest.shortTest
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma norm_shortTest_rotated {Δ c : ℝ} (hΔ : 1 ≤ Δ) (T : ℝ)
    (hc : c ∈ Icc (0 : ℝ) (1/4)) (t : ℝ) :
    ‖SpectralTest.shortTest T Δ (-I*((c : ℂ)+(t : ℂ)*I))‖ ≤
      (2/Real.cos 1)*paired T Δ 0 t := by
  have hz : |(-I*((c : ℂ)+(t : ℂ)*I)).im| ≤ 1 := by
    simp only [neg_mul,Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
      mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero,abs_neg]
    rw [abs_of_nonneg hc.1]
    linarith [hc.2]
  have h := norm_shortTest_strip hΔ T hz
  simpa only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,
    mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero,neg_zero,neg_neg,
    neg_one_mul,zero_sub,paired,packet,pow_zero,mul_one,sub_neg_eq_add] using h

lemma exists_weighted_moment (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ T Δ : ℝ,
    1 ≤ Δ → Δ ≤ T → Integrable (fun t : ℝ => (1+|t|)^n*‖SpectralTest.shortTest T Δ (t : ℂ)‖) ∧
      (∫ t : ℝ, (1+|t|)^n*‖SpectralTest.shortTest T Δ (t : ℂ)‖) ≤ C*Δ*T^n := by
  obtain ⟨M,hM,hm⟩ := exists_paired_moment n
  refine ⟨(2/Real.cos 1)*M,by have := cos_one_pos; positivity,fun T Δ hΔ hΔT => ?_⟩
  have hT : 1 ≤ T := hΔ.trans hΔT
  have hΔ0 : 0 < Δ := by linarith
  have hb (t : ℝ) : (1+|t|)^n*‖SpectralTest.shortTest T Δ (t : ℂ)‖ ≤ (2/Real.cos 1)*paired T Δ n t := by
    have h := norm_shortTest_strip hΔ T (show |(t : ℂ).im| ≤ 1 by simp)
    simp only [Complex.ofReal_re] at h
    apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    unfold paired packet
    rw [sub_neg_eq_add]
    ring
  have hi : Integrable (fun t : ℝ => (1+|t|)^n*‖SpectralTest.shortTest T Δ (t : ℂ)‖) := by
    apply (((hm T Δ hT hΔ0 hΔT).1).const_mul (2/Real.cos 1)).mono'
      (((by fun_prop : Continuous (fun t : ℝ => (1+|t|)^n)).mul (SpectralTest.continuous_shortTest_real T Δ).norm).aestronglyMeasurable)
    filter_upwards [] with t
    change ‖(1+|t|)^n*‖SpectralTest.shortTest T Δ (t : ℂ)‖‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hb t
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ t : ℝ, (2/Real.cos 1)*paired T Δ n t :=
      integral_mono hi (((hm T Δ hT hΔ0 hΔT).1).const_mul _) hb
    _ = (2/Real.cos 1)*∫ t : ℝ, paired T Δ n t := integral_const_mul _ _
    _ ≤ (2/Real.cos 1)*(M*Δ*T^n) :=
      mul_le_mul_of_nonneg_left (hm T Δ hT hΔ0 hΔT).2 (by have := cos_one_pos; positivity)
    _ = _ := by ring

end DirichletWeylBound.ShortTestBounds
