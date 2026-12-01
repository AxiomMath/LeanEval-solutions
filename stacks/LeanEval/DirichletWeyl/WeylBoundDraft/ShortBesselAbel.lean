module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSpectralComplex

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace DirichletWeylBound.ShortBesselAbel

lemma norm_cpow_imaginary_halfplane (τ : ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖z^(I*(τ : ℂ))‖ ≤ Real.exp (Real.pi*|τ|/2) := by
  have h := Complex.norm_cpow_le z (I*(τ : ℂ))
  simp only [mul_re,I_re,ofReal_re,I_im,ofReal_im,mul_zero,one_mul,zero_mul,sub_zero,Real.rpow_zero,
    mul_im,zero_add,one_div,← Real.exp_neg] at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |Complex.arg z*τ| := neg_le_abs _
    _ = |Complex.arg z| *|τ| := abs_mul _ _
    _ ≤ (Real.pi/2)*|τ| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi_div_two_iff.mpr hz) (abs_nonneg τ)
    _ = _ := by ring

lemma exp_abs_le_two_cosh (r : ℝ) : Real.exp |r| ≤ 2*Real.cosh r := by
  rw [← Real.cosh_abs,Real.cosh_eq]
  linarith [Real.exp_pos (-|r|)]

lemma norm_besseli_pair_le (t : ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖BesselSpectralComplex.besseli (I*(2*t : ℝ)) z‖ ≤
      4*(Real.cosh (Real.pi*t))^2*Real.exp ‖z‖ := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc : 0 < Real.sqrt (Real.cosh (Real.pi*(2*t))) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hΓ : ‖Complex.Gamma (I*(2*t : ℝ)+1/2)‖ = Real.sqrt Real.pi/Real.sqrt (Real.cosh (Real.pi*(2*t))) := by
    rw [add_comm]
    exact BesselJ.norm_Gamma_half_imaginary (2*t)
  have hpow : ‖(z/2)^(I*(2*t : ℝ))‖ ≤ 2*Real.cosh (Real.pi*t) := by
    apply (norm_cpow_imaginary_halfplane (2*t) (by simpa using div_nonneg hz (by norm_num : (0:ℝ) ≤ 2))).trans
    have he : Real.pi*|2*t|/2 = |Real.pi*t| := by rw [abs_mul,abs_mul,abs_of_pos Real.pi_pos]; norm_num; ring
    rw [he]
    exact exp_abs_le_two_cosh _
  have hs : Real.sqrt (Real.cosh (Real.pi*(2*t))) ≤ 2*Real.cosh (Real.pi*t) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [show Real.pi*(2*t) = 2*(Real.pi*t) by ring,Real.cosh_two_mul]
      nlinarith [sq_nonneg (Real.cosh (Real.pi*t)),Real.cosh_sq_sub_sinh_sq (Real.pi*t)]
  rw [BesselSpectralComplex.besseli,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpi,hΓ]
  calc
    _ ≤ ((2*Real.cosh (Real.pi*t))/(Real.sqrt Real.pi*(Real.sqrt Real.pi/Real.sqrt (Real.cosh (Real.pi*(2*t))))))*
        (Real.pi*Real.exp ‖z‖) :=
      mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity))
        (BesselSpectralComplex.norm_iIntegral_imaginary_le (2*t) z) (norm_nonneg _) (by positivity)
    _ = (2*Real.cosh (Real.pi*t))*Real.sqrt (Real.cosh (Real.pi*(2*t)))*Real.exp ‖z‖ := by
      field_simp
      rw [Real.sq_sqrt Real.pi_pos.le]
    _ ≤ (2*Real.cosh (Real.pi*t))*(2*Real.cosh (Real.pi*t))*Real.exp ‖z‖ := by gcongr
    _ = _ := by ring

lemma norm_regularized_tanh_le {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1) (x t : ℝ) :
    ‖BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ)‖ ≤
      2*Real.pi*Real.exp (1+|x|) := by
  have hz₁ : ‖(η : ℂ)+I*(x : ℂ)‖ ≤ 1+|x| := by
    have h := norm_add_le (η : ℂ) (I*(x : ℂ))
    simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη.1] at h
    linarith [hη.2]
  have hz₂ : ‖(η : ℂ)-I*(x : ℂ)‖ ≤ 1+|x| := by
    have h := norm_sub_le (η : ℂ) (I*(x : ℂ))
    simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη.1] at h
    linarith [hη.2]
  have hi (z : ℂ) (hz : 0 ≤ z.re) (hzn : ‖z‖ ≤ 1+|x|) :
      ‖BesselSpectralComplex.besseli (I*(2*t : ℝ)) z‖ ≤ 4*(Real.cosh (Real.pi*t))^2*Real.exp (1+|x|) ∧
      ‖BesselSpectralComplex.besseli (-(I*(2*t : ℝ))) z‖ ≤ 4*(Real.cosh (Real.pi*t))^2*Real.exp (1+|x|) := by
    constructor
    · exact (norm_besseli_pair_le t hz).trans (by gcongr)
    · have h := norm_besseli_pair_le (-t) hz
      rw [show I*(2*(-t) : ℝ) = -(I*(2*t : ℝ)) by push_cast; ring,mul_neg,Real.cosh_neg] at h
      exact h.trans (by gcongr)
  have h₁ := hi _ (by simp; exact hη.1.le) hz₁
  have h₂ := hi _ (by simp; exact hη.1.le) hz₂
  have hp := norm_sub_le (BesselSpectralComplex.besseli (-(I*(2*t : ℝ))) ((η : ℂ)+I*x))
    (BesselSpectralComplex.besseli (I*(2*t : ℝ)) ((η : ℂ)+I*x))
  have hm := norm_sub_le (BesselSpectralComplex.besseli (-(I*(2*t : ℝ))) ((η : ℂ)-I*x))
    (BesselSpectralComplex.besseli (I*(2*t : ℝ)) ((η : ℂ)-I*x))
  rw [BesselSpectralComplex.regularizedCosh_tanh η x t hη.1,norm_mul]
  have hc : ‖(Real.pi : ℂ)/(8*I*(Real.cosh (Real.pi*t) : ℂ)^2)‖ =
      Real.pi/(8*(Real.cosh (Real.pi*t))^2) := by
    simp only [norm_div,norm_mul,norm_ofNat,norm_I,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,abs_of_pos (Real.cosh_pos _)]
  rw [hc]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
  calc
    _ ≤ (Real.pi/(8*(Real.cosh (Real.pi*t))^2))*(16*(Real.cosh (Real.pi*t))^2*Real.exp (1+|x|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by field_simp; norm_num

end DirichletWeylBound.ShortBesselAbel
