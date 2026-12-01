module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInterior
public import LeanEval.DirichletWeyl.WeylBoundDraft.WideGaussianScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WideBesselScalar
open Complex MeasureTheory Set Filter LowPlusBessel
open scoped Topology

lemma exists_gamma_wide_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ (a u : ℝ), a ∈ Icc (1 / 2 : ℝ) (5/2) →
    ‖Complex.Gamma ((a : ℂ) + I * (u : ℂ))‖ ≤ M * Real.exp (12 * |u|) ∧
    ‖Complex.Gamma ((a : ℂ) + I * (u : ℂ))‖⁻¹ ≤ M * Real.exp (12 * |u|) := by
  have hc : ContinuousOn (fun a : ℝ => Complex.Gamma (a : ℂ)) (Icc (1 / 2 : ℝ) (5/2)) := by
    intro a ha
    exact ((differentiableAt_Gamma_of_re_pos (by simpa using (show 0 < a by linarith [ha.1]))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hci : Continuous (fun a : ℝ => (Complex.Gamma (a : ℂ))⁻¹) := by
    simpa only [one_div, Function.comp_def] using Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hci.continuousOn
  refine ⟨max 1 (max A B), le_max_left _ _, ?_⟩
  intro a u ha
  have hM0 : 0 < max 1 (max A B) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha0 : 0 < a := by linarith [ha.1]
  have hGa : 0 < ‖Complex.Gamma (a : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using ha0))
  have hGu : 0 < ‖Complex.Gamma ((a : ℂ) + I * (u : ℂ))‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using ha0))
  have hA' : ‖Complex.Gamma (a : ℂ)‖ ≤ max 1 (max A B) :=
    (hA a ha).trans ((le_max_left A B).trans (le_max_right _ _))
  have hB' : ‖Complex.Gamma (a : ℂ)‖⁻¹ ≤ max 1 (max A B) := by
    simpa only [norm_inv] using (hB a ha).trans ((le_max_right A B).trans (le_max_right 1 _))
  constructor
  · have h := Submission.GammaVerticalShift.Gamma_vertical_shift (a := a) (by linarith [ha.1]) 0 u
    simp only [zero_add, Complex.ofReal_zero, mul_zero, add_zero] at h
    nlinarith [Real.exp_pos (12 * |u|)]
  · have h := Submission.GammaVerticalShift.Gamma_vertical_shift (a := a) (by linarith [ha.1]) u (-u)
    simp only [add_neg_cancel, Complex.ofReal_zero, mul_zero, add_zero, abs_neg] at h
    calc
      _ ≤ Real.exp (12 * |u|) * ‖Complex.Gamma (a : ℂ)‖⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div]
        exact (div_le_div_iff₀ hGu hGa).mpr (by simpa only [one_mul] using h)
      _ ≤ _ := by nlinarith [Real.exp_pos (12 * |u|)]

lemma norm_canceledRatio_wide_le {M : ℝ} (hM : 1≤M)
    (hΓ : ∀a u : ℝ, a∈Icc (1/2:ℝ) (5/2) →
      ‖Gamma ((a:ℂ)+I*(u:ℂ))‖≤M*Real.exp (12*|u|))
    {c : ℝ} (hc : c∈Icc (0:ℝ) (3/4)) (u : ℝ) :
    ‖canceledRatio ((c:ℂ)+(u:ℂ)*I)‖≤M^2/Real.pi*Real.exp (24*|u|) := by
  have hp := hΓ (3/2+c) u (by constructor <;> linarith [hc.1,hc.2])
  have hm := hΓ (3/2-c) (-u) (by constructor <;> linarith [hc.1,hc.2])
  simp only [abs_neg] at hm
  rw [canceledRatio,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have he1 : (3/2:ℂ)+((c:ℂ)+(u:ℂ)*I)=((3/2+c:ℝ):ℂ)+I*(u:ℂ) := by push_cast;ring
  have he2 : (3/2:ℂ)-((c:ℂ)+(u:ℂ)*I)=((3/2-c:ℝ):ℂ)+I*((-u:ℝ):ℂ) := by push_cast;ring
  rw [he1,he2]
  calc
    _ ≤ (M*Real.exp (12*|u|))*(M*Real.exp (12*|u|))/Real.pi := by gcongr
    _ = _ := by rw [show 24*|u|=12*|u|+12*|u| by ring,Real.exp_add];ring

lemma norm_rotated_gaussian_wide_le {T c : ℝ} (hT : 1≤T) (hc : c∈Icc (0:ℝ) (3/4)) (u : ℝ) :
    ‖Complex.exp ((((c:ℂ)+(u:ℂ)*I)/(T:ℂ))^2)‖≤
      Real.exp (9/16)*Real.exp (-(u/T)^2) := by
  have hT0 : 0<T := by linarith
  rw [norm_rotated_gaussian,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd : 0≤c/T := div_nonneg hc.1 hT0.le
  have hd' : c/T≤3/4 := (div_le_iff₀ hT0).mpr (by nlinarith [hc.2])
  nlinarith

lemma cos_three_quarters_neg : Real.cos (Real.pi*(3/4))<0 := by
  have he : Real.pi*(3/4)=Real.pi-Real.pi/4 := by ring
  rw [he,Real.cos_pi_sub,Real.cos_pi_div_four]
  have h : 0<Real.sqrt 2 := by positivity
  linarith

lemma norm_canceledRatio_three_quarters_mul_sqrt_le (u : ℝ) :
    ‖canceledRatio ((3/4:ℂ)+(u:ℂ)*I)‖*Real.sqrt (Real.cosh (Real.pi*(2*u))) ≤
      (2/|Real.cos (Real.pi*(3/4))|)*(1+|u|)^2 := by
  have hcos : 0 < |Real.cos (Real.pi*(3/4))| := abs_pos.mpr (ne_of_lt cos_three_quarters_neg)
  have h1 : (1/2:ℂ)+((3/4:ℂ)+(u:ℂ)*I)≠0 := by
    intro he;have hh := congrArg Complex.re he;norm_num at hh
  have h2 : (1/2:ℂ)-((3/4:ℂ)+(u:ℂ)*I)≠0 := by
    intro he;have hh := congrArg Complex.re he;norm_num at hh
  have hden : |Real.cos (Real.pi*(3/4))| *Real.cosh (Real.pi*u)≤
      ‖Complex.cos ((Real.pi:ℂ)*((3/4:ℂ)+(u:ℂ)*I))‖ := by
    have hh := Complex.abs_re_le_norm (Complex.cos ((Real.pi:ℂ)*((3/4:ℂ)+(u:ℂ)*I)))
    have hre : (Complex.cos ((Real.pi:ℂ)*((3/4:ℂ)+(u:ℂ)*I))).re =
        Real.cos (Real.pi*(3/4))*Real.cosh (Real.pi*u) := by
      rw [show (Real.pi:ℂ)*((3/4:ℂ)+(u:ℂ)*I)=((Real.pi*(3/4):ℝ):ℂ)+((Real.pi*u:ℝ):ℂ)*I by push_cast;ring,
        Complex.cos_add_mul_I]
      simp only [← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_sinh,
        sub_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero]
    simpa only [hre,abs_mul,abs_of_pos (Real.cosh_pos _)] using hh
  have hnum : ‖(1/4:ℂ)-((3/4:ℂ)+(u:ℂ)*I)^2‖≤(1+|u|)^2 := by
    have hh := norm_sub_le (1/4:ℂ) (((3/4:ℂ)+(u:ℂ)*I)^2)
    rw [norm_pow,Complex.sq_norm,Complex.normSq_apply] at hh
    norm_num at hh
    nlinarith [sq_abs u,abs_nonneg u]
  rw [canceledRatio_eq h1 h2,norm_div]
  calc
    _ ≤ ((1+|u|)^2/(|Real.cos (Real.pi*(3/4))| *Real.cosh (Real.pi*u)))*(2*Real.cosh (Real.pi*u)) := by
      apply mul_le_mul _ (sqrt_cosh_two_le u) (Real.sqrt_nonneg _) (by positivity)
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by field_simp

lemma exists_inverse_Gamma_two_bound : ∃C : ℝ, 0<C ∧ ∀τ : ℝ,
    ‖Gamma ((2:ℂ)+I*(τ:ℂ))‖⁻¹ ≤
      C*Real.sqrt (Real.cosh (Real.pi*τ))/‖(1/2:ℂ)+I*(τ:ℂ)‖ := by
  obtain ⟨C,hC,hb⟩ := GL2InteriorGamma.exists_Gamma_negative_shift (1/2) 2 (by norm_num)
  refine ⟨C/Real.sqrt Real.pi,by positivity,?_⟩
  intro τ
  have h := hb 2 (1/2) τ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only at h
  push_cast at h
  have hp : (1+|τ|)^(-(1/2:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg τ)) (by norm_num)
  have h' : ‖Gamma ((3/2:ℂ)+I*(τ:ℂ))‖≤C*‖Gamma ((2:ℂ)+I*(τ:ℂ))‖ := by
    apply h.trans
    calc
      _ ≤ C*1*‖Gamma ((2:ℂ)+I*(τ:ℂ))‖ := by gcongr
      _ = _ := by ring
  have hG : 0<‖Gamma ((2:ℂ)+I*(τ:ℂ))‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by norm_num))
  have hH : 0<‖Gamma ((3/2:ℂ)+I*(τ:ℂ))‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by norm_num))
  have hn : 0<‖(1/2:ℂ)+I*(τ:ℂ)‖ := norm_pos_iff.mpr (half_add_imaginary_ne_zero τ)
  have he : Gamma ((3/2:ℂ)+I*(τ:ℂ))=((1/2:ℂ)+I*(τ:ℂ))*Gamma ((1/2:ℂ)+I*(τ:ℂ)) := by
    rw [show (3/2:ℂ)+I*(τ:ℂ)=((1/2:ℂ)+I*(τ:ℂ))+1 by ring]
    exact Gamma_add_one _ (half_add_imaginary_ne_zero τ)
  calc
    _ ≤ C/‖Gamma ((3/2:ℂ)+I*(τ:ℂ))‖ := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ hG hH).mpr (by simpa only [one_mul] using h')
    _ = _ := by
      rw [he,norm_mul,BesselJ.norm_Gamma_half_imaginary]
      have hc := Real.sqrt_pos.mpr (Real.cosh_pos (Real.pi*τ))
      have hpi := Real.sqrt_pos.mpr Real.pi_pos
      field_simp

end DirichletWeylBound.WideBesselScalar
