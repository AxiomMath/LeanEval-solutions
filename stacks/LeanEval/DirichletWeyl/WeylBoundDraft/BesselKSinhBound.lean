module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIKConnection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselKSinhBound
open Complex MeasureTheory Set BesselI

/-- Real-argument Poisson normalization retains the sharp cosh growth in imaginary order. -/
lemma norm_I_imaginary_le (τ : ℝ) {x : ℝ} (hx : 0<x) :
    ‖besseli (I*(τ:ℂ)) x‖≤Real.exp x*Real.sqrt (Real.cosh (Real.pi*τ)) := by
  have hi : ‖angularIntegral 0 (I*(τ:ℂ)) x‖≤Real.exp x*Real.pi := by
    have hb := norm_integral_le_of_norm_le
      ((BesselJ.integrable_weight_norm (ν:=0) (by norm_num)).const_mul (Real.exp x))
      (show ∀ᵐu ∂volume.restrict (Ioo (-1:ℝ) 1),
        ‖angularJet 0 (I*(τ:ℂ)) x u‖≤Real.exp x*(1-u^2)^((0:ℂ).re-1/2) from by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have h := norm_angularJet_le 0 (I*(τ:ℂ)) x hu
        rw [abs_of_pos hx,BesselJ.norm_weight _ hu] at h
        simpa using h)
    simpa only [angularIntegral,integral_const_mul,zero_re,zero_sub,
      BesselJ.integral_weight_half] using hb
  rw [besseli,BesselJ.normalization,norm_mul,norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [mul_re,I_re,ofReal_re,I_im,ofReal_im,zero_mul,mul_zero,sub_self,Real.rpow_zero]
  rw [add_comm (I*(τ:ℂ)),BesselJ.norm_Gamma_half_imaginary]
  calc
    _≤1/(Real.sqrt Real.pi*(Real.sqrt Real.pi/Real.sqrt (Real.cosh (Real.pi*τ))))*
        (Real.exp x*Real.pi) := by gcongr
    _=_ := by
      have hp := Real.sq_sqrt Real.pi_pos.le
      have hc := Real.sqrt_pos.mpr (Real.cosh_pos (Real.pi*τ))
      have hpi := Real.sqrt_pos.mpr Real.pi_pos
      field_simp
      nlinarith

lemma norm_I_two_div_cosh_le (t : ℝ) {x : ℝ} (hx : 0<x) :
    ‖besseli (I*(2*t:ℝ)) x/(Real.cosh (Real.pi*t):ℂ)‖≤Real.sqrt 2*Real.exp x := by
  have hc := Real.cosh_pos (Real.pi*t)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  apply (norm_I_imaginary_le (2*t) hx).trans
  have he : Real.cosh (Real.pi*(2*t))≤2*Real.cosh (Real.pi*t)^2 := by
    rw [show Real.pi*(2*t)=2*(Real.pi*t) by ring,Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi*t)]
  calc
    _≤Real.exp x*Real.sqrt (2*Real.cosh (Real.pi*t)^2) := by gcongr
    _=_ := by rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq hc.le];ring

/-- Uniform in t, including zero; no inverse sinh or extra spectral moment is needed. -/
theorem norm_K_sinh_le (t : ℝ) {x : ℝ} (hx : 0<x) :
    ‖BesselK.K (I*(2*t:ℝ)) x*(Real.sinh (Real.pi*t):ℂ)‖≤Real.pi*Real.exp x := by
  have hp := norm_I_two_div_cosh_le t hx
  have hm := norm_I_two_div_cosh_le (-t) hx
  simp only [mul_neg,ofReal_neg,Real.cosh_neg] at hm
  rw [BesselIKConnection.imaginary_connection t hx,sub_div,norm_mul,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_I]
  norm_num only [norm_ofNat,mul_one]
  calc
    _≤(Real.pi/4)*(Real.sqrt 2*Real.exp x+Real.sqrt 2*Real.exp x) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hm hp)) (by positivity)
    _≤Real.pi*Real.exp x := by
      have hs : Real.sqrt 2≤2 := by norm_num
      nlinarith [Real.pi_pos,Real.exp_pos x,
        mul_le_mul_of_nonneg_right hs (mul_nonneg Real.pi_pos.le (Real.exp_pos x).le)]

end DirichletWeylBound.BesselKSinhBound
