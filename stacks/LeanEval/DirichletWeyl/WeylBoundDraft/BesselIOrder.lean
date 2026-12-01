module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselI
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowPlusBessel

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselIOrder

open Complex MeasureTheory Set Filter BesselI
open scoped Topology

lemma norm_exp_coord_le (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖Complex.exp ((x : ℂ)*(u : ℂ))‖ ≤ Real.exp |x| := by
  rw [Complex.norm_exp]
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self (x*u)).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨hu.1.le,hu.2.le⟩))

lemma hasDerivAt_angularJet_order (ν : ℂ) (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun μ : ℂ => angularJet 0 μ x u)
      ((Real.log (1-u^2) : ℂ)*angularJet 0 ν x u) ν := by
  have h := (LowPlusBessel.hasDerivAt_integrand_order ν 0 hu).const_mul (Complex.exp ((x : ℂ)*(u : ℂ)))
  have hf : (fun μ : ℂ => angularJet 0 μ x u) =
      fun μ : ℂ => Complex.exp ((x : ℂ)*(u : ℂ)) * BesselJ.integrand μ 0 u := by
    funext μ
    simp [angularJet,BesselJ.integrand]
  rw [hf]
  refine h.congr_deriv ?_
  simp [angularJet,BesselJ.integrand]
  ring

lemma norm_order_derivative_le {a δ : ℝ} (hδ : 0 < δ) {ν : ℂ} (hν : a ≤ ν.re)
    (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖(Real.log (1-u^2) : ℂ)*angularJet 0 ν x u‖ ≤
      (Real.exp |x| *δ⁻¹)*(1-u^2)^(a-1/2-δ) := by
  have he : (Real.log (1-u^2) : ℂ)*angularJet 0 ν x u =
      Complex.exp ((x : ℂ)*(u : ℂ))*((Real.log (1-u^2) : ℂ)*BesselJ.integrand ν 0 u) := by
    simp [angularJet,BesselJ.integrand]
    ring
  rw [he,norm_mul,mul_assoc]
  exact mul_le_mul (norm_exp_coord_le x hu) (LowPlusBessel.norm_order_derivative_le hδ hν 0 hu)
    (norm_nonneg _) (Real.exp_pos _).le

lemma hasDerivAt_angularIntegral_order {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) (x : ℝ) :
    HasDerivAt (fun μ : ℂ => angularIntegral 0 μ x)
      (∫ u in Ioo (-1 : ℝ) 1, (Real.log (1-u^2) : ℂ)*angularJet 0 ν x u) ν := by
  let δ : ℝ := (ν.re+1/2)/4
  let a : ℝ := ν.re-δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have ha : -(1/2 : ℝ) < a-δ := by dsimp [a,δ]; linarith
  have hn : {μ : ℂ | a < μ.re} ∈ 𝓝 ν :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [a]; linarith)
  have hm : ∀ᶠ μ in 𝓝 ν, AEStronglyMeasurable (angularJet 0 μ x) (volume.restrict (Ioo (-1) 1)) := by
    filter_upwards [hn] with μ hμ
    exact (integrable_angularJet 0 (ν := μ) (by change a < μ.re at hμ; linarith) x).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun u : ℝ => (Real.log (1-u^2) : ℂ)*angularJet 0 ν x u)
      (volume.restrict (Ioo (-1) 1)) := by
    exact (by fun_prop : Measurable (fun u : ℝ => (Real.log (1-u^2) : ℂ))).aestronglyMeasurable.mul
      (integrable_angularJet 0 hν x).aestronglyMeasurable
  have hb : ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ μ ∈ {μ : ℂ | a < μ.re},
      ‖(Real.log (1-u^2) : ℂ)*angularJet 0 μ x u‖ ≤
        (Real.exp |x| *δ⁻¹)*(1-u^2)^(a-1/2-δ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact fun μ hμ => norm_order_derivative_le hδ hμ.le x hu
  have hi : IntegrableOn (fun u : ℝ => (Real.exp |x| *δ⁻¹)*(1-u^2)^(a-1/2-δ)) (Ioo (-1) 1) := by
    have h := (BesselJ.integrable_weight_norm (ν := ((a-δ : ℝ) : ℂ)) (by simpa using ha)).const_mul (Real.exp |x| *δ⁻¹)
    simpa only [IntegrableOn,Complex.ofReal_re,show a-δ-1/2=a-1/2-δ by ring] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm (integrable_angularJet 0 hν x)
    hm' hb hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact fun μ _ => hasDerivAt_angularJet_order μ x hu)).2

lemma differentiableAt_besseli_order {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℂ (fun μ : ℂ => besseli μ x) ν := by
  have hc : Differentiable ℂ (fun μ : ℂ => ((x/2 : ℝ) : ℂ)^μ) :=
    differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (show x/2 ≠ 0 by positivity)))
  have hg : Differentiable ℂ (fun μ : ℂ => (Complex.Gamma (μ+1/2))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (by fun_prop)
  have h := (((hc ν).mul (hg ν)).div_const (Real.sqrt Real.pi : ℂ)).mul
    (hasDerivAt_angularIntegral_order hν x).differentiableAt
  have hf : (fun μ : ℂ => besseli μ x) =
      (fun x_1 ↦ ((fun μ : ℂ ↦ ((x/2 : ℝ) : ℂ)^μ) * fun μ ↦ (Complex.Gamma (μ + 1 / 2))⁻¹) x_1 /
        (Real.sqrt Real.pi : ℂ)) * fun μ ↦ angularIntegral 0 μ x := by
    funext μ
    simp only [besseli,BesselJ.normalization,Pi.mul_apply,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hf]
  exact h

lemma norm_angularIntegral_le {ν : ℂ} (hν : 0 ≤ ν.re) (x : ℝ) :
    ‖angularIntegral 0 ν x‖ ≤ Real.exp |x| *Real.pi := by
  have hi := BesselJ.integrable_weight_norm (ν := 0) (by norm_num)
  norm_num only [zero_re,zero_sub] at hi
  have hb : ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖angularJet 0 ν x u‖ ≤ Real.exp |x| *(1-u^2)^(-(1/2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply (norm_angularJet_le 0 ν x hu).trans
    rw [BesselJ.norm_weight ν hu]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_exponent_ge (BesselJ.one_sub_sq_pos hu) (by nlinarith [sq_nonneg u]) (by linarith)
  have h := norm_integral_le_of_norm_le (hi.const_mul (Real.exp |x|)) hb
  simpa only [angularIntegral,integral_const_mul,BesselJ.integral_weight_half] using h

lemma norm_besseli_imaginary_le (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖besseli (I*(τ : ℂ)) x‖ ≤ Real.exp |x| *Real.sqrt (Real.cosh (Real.pi*τ)) := by
  have hi := norm_angularIntegral_le (ν := I*(τ : ℂ)) (by simp) x
  rw [besseli,BesselJ.normalization,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp only [mul_re,I_re,ofReal_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,Real.rpow_zero]
  have hg : I*(τ : ℂ)+1/2=(1/2 : ℂ)+I*(τ : ℂ) := by ring
  rw [hg,BesselJ.norm_Gamma_half_imaginary]
  apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq
  have hp := Real.sq_sqrt Real.pi_pos.le
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  have hc := Real.sqrt_pos.mpr (Real.cosh_pos (Real.pi*τ))
  field_simp
  rw [hp]

lemma norm_besseli_two_imaginary_div_cosh_le (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖besseli (I*(2*t : ℝ)) x/(Real.cosh (Real.pi*t) : ℂ)‖ ≤ Real.exp |x| *2 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
  apply (div_le_iff₀ (Real.cosh_pos _)).mpr
  apply (norm_besseli_imaginary_le (2*t) hx).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := LowPlusBessel.sqrt_cosh_two_le t
  exact h

lemma continuous_besseli_imaginary {x : ℝ} (hx : 0 < x) :
    Continuous (fun t : ℝ => besseli (I*(t : ℂ)) x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h : ContinuousAt (fun μ : ℂ => besseli μ x) (I*(t : ℂ)) :=
    (differentiableAt_besseli_order (by simp) hx).continuousAt
  exact h.comp (f := fun s : ℝ => I*(s : ℂ)) (by fun_prop : ContinuousAt (fun s : ℝ => I*(s : ℂ)) t)

/-- A fixed-in-order damping factor makes all Poisson bounds uniform in the argument. -/
noncomputable def dampedAngular (ν : ℂ) (x : ℝ) : ℂ :=
  (Real.exp (-|x|) : ℂ)*angularIntegral 0 ν x

noncomputable def dampedI (ν : ℂ) (x : ℝ) : ℂ :=
  (Real.exp (-|x|) : ℂ)*besseli ν x

lemma dampedI_eq (ν : ℂ) (x : ℝ) :
    dampedI ν x = BesselJ.normalization ν x*dampedAngular ν x := by
  dsimp [dampedI,dampedAngular,besseli]
  ring

lemma exp_mul_dampedI (ν : ℂ) (x : ℝ) :
    (Real.exp |x| : ℂ)*dampedI ν x = besseli ν x := by
  rw [dampedI,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    Complex.ofReal_one,one_mul]

lemma norm_dampedAngular_le {ν : ℂ} (hν : 0 ≤ ν.re) (x : ℝ) :
    ‖dampedAngular ν x‖ ≤ Real.pi := by
  rw [dampedAngular,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-|x|)*(Real.exp |x| *Real.pi) :=
      mul_le_mul_of_nonneg_left (norm_angularIntegral_le hν x) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

lemma norm_dampedI_imaginary_le (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖dampedI (I*(τ : ℂ)) x‖ ≤ Real.sqrt (Real.cosh (Real.pi*τ)) := by
  rw [dampedI,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-|x|)*(Real.exp |x| *Real.sqrt (Real.cosh (Real.pi*τ))) :=
      mul_le_mul_of_nonneg_left (norm_besseli_imaginary_le τ hx) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

lemma differentiableAt_dampedI_order {ν : ℂ} (hν : -(1/2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℂ (fun μ : ℂ => dampedI μ x) ν :=
  (differentiableAt_besseli_order hν hx).const_mul _

lemma continuous_dampedI_imaginary {x : ℝ} (hx : 0 < x) :
    Continuous (fun t : ℝ => dampedI (I*(t : ℂ)) x) :=
  (continuous_besseli_imaginary hx).const_mul _

end DirichletWeylBound.BesselIOrder
