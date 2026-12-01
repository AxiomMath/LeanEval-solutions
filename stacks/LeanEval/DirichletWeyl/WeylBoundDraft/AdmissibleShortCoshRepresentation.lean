module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCoshAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortBesselAbel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortCoshRepresentation

open Complex MeasureTheory Set Filter
open scoped Topology

/-- Literal short-height coupled kernel, with the same full-real normalization as the low branch. -/
def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x t : ℝ) : ℂ :=
  PlusBesselTransform.kernel (fun u : ℝ => AdmissibleShortTest.test T Δ (u : ℂ)) x t *
    GL2AFEWeight.weight χ 1 t y₁ * GL2AFEWeight.weight χ 2 t y₂

def transform {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x : ℝ) : ℂ :=
  (2*I)*∫ t : ℝ, integrand χ T Δ y₁ y₂ x t

/-- The genuine shared-weight spectral density, before its hyperbolic factor. -/
def density {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ t : ℝ) : ℂ :=
  (t : ℂ)*AdmissibleShortTest.test T Δ (t : ℂ)*GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂

lemma continuous_density {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ : ℝ) {y₁ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : Continuous (density χ T Δ y₁ y₂) := by
  have h₁ := CoupledPlusInterior.continuous_weight_deriv χ 1 (by norm_num) 0 hy₁
  have h₂ := CoupledPlusInterior.continuous_weight_deriv χ 2 (by norm_num) 0 hy₂
  simp only [iteratedDeriv_zero] at h₁ h₂
  exact (((Complex.continuous_ofReal.mul (AdmissibleShortTest.continuous_real T Δ)).mul h₁).mul h₂)

lemma exists_density_bound : ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T Δ y₁ y₂ t : ℝ), 0 < y₁ → 0 < y₂ →
      ‖density χ T Δ y₁ y₂ t‖ ≤ C*((1+|t|)*‖AdmissibleShortTest.test T Δ (t : ℂ)‖) := by
  let C₁ := CoupledPlusInterior.weightConstant 1 (by norm_num) 0
  let C₂ := CoupledPlusInterior.weightConstant 2 (by norm_num) 0
  have hC₁ : 0 < C₁ := CoupledPlusInterior.weightConstant_pos 1 (by norm_num) 0
  have hC₂ : 0 < C₂ := CoupledPlusInterior.weightConstant_pos 2 (by norm_num) 0
  refine ⟨C₁*C₂,mul_pos hC₁ hC₂,?_⟩
  intro q χ T Δ y₁ y₂ t hy₁ hy₂
  have h₁ := CoupledPlusInterior.normalized_weight_le χ 1 (by norm_num) 0 t hy₁
  have h₂ := CoupledPlusInterior.normalized_weight_le χ 2 (by norm_num) 0 t hy₂
  simp only [pow_zero,one_mul,iteratedDeriv_zero] at h₁ h₂
  rw [density,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (1+|t|)*‖AdmissibleShortTest.test T Δ (t : ℂ)‖*C₁*C₂ := by gcongr; linarith [abs_nonneg t]
    _ = _ := by ring

lemma integrable_density {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : Integrable (density χ T Δ y₁ y₂) := by
  obtain ⟨C,hC,hb⟩ := exists_density_bound
  obtain ⟨M,hM,hi⟩ := AdmissibleShortTest.exists_weighted_moment 1
  have hh := (hi T Δ hΔ hΔT).1
  simp only [pow_one] at hh
  exact (hh.const_mul C).mono' (continuous_density χ T Δ hy₁ hy₂).aestronglyMeasurable
    (Eventually.of_forall (fun t => hb χ T Δ y₁ y₂ t hy₁ hy₂))

lemma integrable_exp_cosh {η : ℝ} (hη : 0 < η) : Integrable (fun u : ℝ => Real.exp (-η*Real.cosh u)) := by
  have hi := (BesselK.integrable_integrand (0 : ℂ) hη).norm
  simpa only [BesselK.norm_integrand,Complex.zero_re,zero_mul,add_zero] using hi

/-- Joint integrand for the absolutely convergent Abel regularization. -/
def joint {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ η x t u : ℝ) : ℂ :=
  density χ T Δ y₁ y₂ t*(Real.tanh (Real.pi*t) : ℂ)*
    ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u)*Real.cos (2*t*u) : ℝ) : ℂ)

lemma integrable_joint {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ η : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hη : 0 < η) (x : ℝ) :
    Integrable (Function.uncurry (joint χ T Δ y₁ y₂ η x)) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hi := (integrable_density χ hΔ hΔT hy₁ hy₂).norm.mul_prod ((integrable_exp_cosh hη).integrableOn (s := Ioi (0 : ℝ)))
  have hc : Continuous (Function.uncurry (joint χ T Δ y₁ y₂ η x)) := by
    unfold Function.uncurry joint
    have ht : Continuous (fun p : ℝ × ℝ => (Real.tanh (Real.pi*p.1) : ℂ)) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      apply Complex.continuous_ofReal.comp
      apply Continuous.div (by fun_prop) (by fun_prop)
      exact fun p => (Real.cosh_pos _).ne'
    exact (((continuous_density χ T Δ hy₁ hy₂).comp continuous_fst).mul ht).mul (by fun_prop)
  apply hi.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    dsimp [Function.uncurry,joint]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ ‖density χ T Δ y₁ y₂ p.1‖*1*(Real.exp (-η*Real.cosh p.2)*1*1) := by
        gcongr
        · exact (Real.abs_tanh_lt_one _).le
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
      _ = _ := by ring)

lemma regularized_fubini {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ η : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hη : 0 < η) (x : ℝ) :
    (∫ u in Ioi (0 : ℝ), ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*
      AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u) =
      ((Δ : ℂ)*(T : ℂ))⁻¹*∫ t : ℝ, density χ T Δ y₁ y₂ t*
        (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ)) := by
  have hs := integral_integral_swap (integrable_joint χ hΔ hΔT hy₁ hy₂ hη x)
  have he (u : ℝ) : ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*
      AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u = ((Δ : ℂ)*(T : ℂ))⁻¹*∫ t : ℝ, joint χ T Δ y₁ y₂ η x t u := by
    rw [AdmissibleShortCoshAmplitude.amplitude,← integral_const_mul,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [joint,density]
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul,← hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [BesselSpectralComplex.regularizedCosh]
  dsimp only [joint]
  rw [integral_const_mul]
  ring

lemma tendsto_regularized_spatial {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (x : ℝ) :
    Tendsto (fun η : ℝ => ∫ u in Ioi (0 : ℝ),
      ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), (Real.cos (x*Real.cosh u) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u)) := by
  have hi := AdmissibleShortCoshAmplitude.integrableOn_amplitude χ hΔ hΔT hy₁ hy₂
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u‖)
  · exact Eventually.of_forall (fun η => by
      have hc : Continuous (fun u : ℝ =>
          ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u) :=
        (by fun_prop : Continuous (fun u : ℝ => ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ))).mul
          (AdmissibleShortCoshAmplitude.contDiff_amplitude χ hΔ hΔT hy₁ hy₂).continuous
      exact hc.aestronglyMeasurable.restrict)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact Eventually.of_forall (fun u => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-η*Real.cosh u) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 ≤ η from le_of_lt hη)) (Real.cosh_pos u).le)
      calc
        _ ≤ (1*1)*‖AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u‖ := by gcongr; exact Real.abs_cos_le_one _
        _ = _ := by ring)
  · exact hi.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun η : ℝ =>
        ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)

lemma integrable_regularized_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ η : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hη : 0 < η) (x : ℝ) :
    Integrable (fun t : ℝ => density χ T Δ y₁ y₂ t*
      (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ))) := by
  have hi := (integrable_joint χ hΔ hΔT hy₁ hy₂ hη x).integral_prod_left
  apply hi.congr
  filter_upwards [] with t
  simp only [Function.uncurry,joint,integral_const_mul,BesselSpectralComplex.regularizedCosh]
  ring

lemma tendsto_regularized_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Tendsto (fun η : ℝ => ∫ t : ℝ, density χ T Δ y₁ y₂ t*
      (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, density χ T Δ y₁ y₂ t*((Real.pi : ℂ)/(4*I*(Real.cosh (Real.pi*t) : ℂ))*
        (BesselJ.J (-(I*(2*t : ℝ))) x-BesselJ.J (I*(2*t : ℝ)) x)))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => ‖density χ T Δ y₁ y₂ t‖*(2*Real.pi*Real.exp (1+|x|)))
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (integrable_regularized_spectral χ hΔ hΔT hy₁ hy₂ hη x).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with η hη hη'
    exact Eventually.of_forall (fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ShortBesselAbel.norm_regularized_tanh_le ⟨hη,hη'.le⟩ x t) (norm_nonneg _))
  · exact (integrable_density χ hΔ hΔT hy₁ hy₂).norm.mul_const _
  · exact Eventually.of_forall (fun t => (BesselSpectralComplex.tendsto_regularizedCosh_tanh t hx).const_mul _)

lemma density_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ t : ℝ) :
    density χ T Δ y₁ y₂ (-t) = -density χ T Δ y₁ y₂ t := by
  have hw (j : ℕ) (y : ℝ) : GL2AFEWeight.weight χ j (-t) y = GL2AFEWeight.weight χ j t y := by
    rw [← GL2ComplexWeight.weight_real,Complex.ofReal_neg,GL2ComplexWeight.weight_neg,GL2ComplexWeight.weight_real]
  simp only [density,Complex.ofReal_neg,AdmissibleShortTest.even,hw,neg_mul]

lemma integrand_eq_density {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x t : ℝ) :
    integrand χ T Δ y₁ y₂ x t =
      density χ T Δ y₁ y₂ t*(BesselJ.J (I*(2*t : ℝ)) x/(Real.cosh (Real.pi*t) : ℂ)) := by
  unfold integrand PlusBesselTransform.kernel density
  ring

lemma integrable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Integrable (integrand χ T Δ y₁ y₂ x) := by
  have hc : Continuous (fun t : ℝ => BesselJ.J (I*(2*t : ℝ)) x/(Real.cosh (Real.pi*t) : ℂ)) := by
    exact ((BesselJ.continuous_J_imaginary hx).comp (by fun_prop)).div (by fun_prop)
      (fun t => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
  simp_rw [show integrand χ T Δ y₁ y₂ x = fun t => density χ T Δ y₁ y₂ t *
    (BesselJ.J (I*(2*t : ℝ)) x/(Real.cosh (Real.pi*t) : ℂ)) from funext (fun t => integrand_eq_density χ T Δ y₁ y₂ x t)]
  apply ((integrable_density χ hΔ hΔT hy₁ hy₂).norm.mul_const (Real.sqrt 2)).mono'
    ((continuous_density χ T Δ hy₁ hy₂).mul hc).aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    change ‖density χ T Δ y₁ y₂ t*(BesselJ.J (I*(2*t : ℝ)) x/(Real.cosh (Real.pi*t) : ℂ))‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (BesselJ.norm_J_two_imaginary_div_cosh_le t hx) (norm_nonneg _))

lemma integrand_neg_eq_density {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x t : ℝ) :
    integrand χ T Δ y₁ y₂ x (-t) =
      -density χ T Δ y₁ y₂ t*(BesselJ.J (-(I*(2*t : ℝ))) x/(Real.cosh (Real.pi*t) : ℂ)) := by
  rw [integrand_eq_density,density_neg]
  simp only [mul_neg,Real.cosh_neg,Complex.ofReal_neg]

lemma limit_integral_eq_transform {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    (∫ t : ℝ, density χ T Δ y₁ y₂ t*((Real.pi : ℂ)/(4*I*(Real.cosh (Real.pi*t) : ℂ))*
      (BesselJ.J (-(I*(2*t : ℝ))) x-BesselJ.J (I*(2*t : ℝ)) x))) =
      ((Real.pi : ℂ)/4)*transform χ T Δ y₁ y₂ x := by
  have hi := integrable_integrand χ hΔ hΔT hy₁ hy₂ hx
  have he (t : ℝ) : density χ T Δ y₁ y₂ t*((Real.pi : ℂ)/(4*I*(Real.cosh (Real.pi*t) : ℂ))*
      (BesselJ.J (-(I*(2*t : ℝ))) x-BesselJ.J (I*(2*t : ℝ)) x)) =
      ((Real.pi : ℂ)*I/4)*(integrand χ T Δ y₁ y₂ x (-t)+integrand χ T Δ y₁ y₂ x t) := by
    rw [integrand_neg_eq_density,integrand_eq_density]
    have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
    field_simp
    ring_nf
    simp [I_sq,sub_eq_add_neg]
  simp_rw [he]
  rw [integral_const_mul,integral_add hi.comp_neg hi,integral_neg_eq_self,transform]
  ring

/-- The actual coupled plus transform in the full-real, positive-2I convention. -/
theorem transform_eq_cosh {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    transform χ T Δ y₁ y₂ x =
      (4/(Real.pi : ℂ))*(Δ : ℂ)*(T : ℂ)*∫ u in Ioi (0 : ℝ),
        (Real.cos (x*Real.cosh u) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u := by
  have hs := (tendsto_regularized_spectral χ hΔ hΔT hy₁ hy₂ hx).const_mul (((Δ : ℂ)*(T : ℂ))⁻¹)
  have hv := tendsto_regularized_spatial χ hΔ hΔT hy₁ hy₂ x
  have he := tendsto_nhds_unique hv (hs.congr' (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (regularized_fubini χ hΔ hΔT hy₁ hy₂ hη x).symm))
  rw [limit_integral_eq_transform χ hΔ hΔT hy₁ hy₂ hx] at he
  rw [he]
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith : T ≠ 0)
  have hΔ0 : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith : Δ ≠ 0)
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end DirichletWeylBound.AdmissibleShortCoshRepresentation
