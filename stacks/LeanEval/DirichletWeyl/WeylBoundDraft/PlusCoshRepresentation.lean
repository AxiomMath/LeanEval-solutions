module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSpectralComplex

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PlusCoshRepresentation

open Complex MeasureTheory Set Filter
open scoped Topology

/-- The genuine shared-weight spectral density, before its hyperbolic factor. -/
def density {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ t : ℝ) : ℂ :=
  (t : ℂ)*SpectralTest.lowTest T (t : ℂ)*GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂

lemma continuous_density {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) {y₁ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : Continuous (density χ T y₁ y₂) := by
  have h₁ := CoupledPlusInterior.continuous_weight_deriv χ 1 (by norm_num) 0 hy₁
  have h₂ := CoupledPlusInterior.continuous_weight_deriv χ 2 (by norm_num) 0 hy₂
  simp only [iteratedDeriv_zero] at h₁ h₂
  exact (((by unfold SpectralTest.lowTest; fun_prop : Continuous (fun t : ℝ => (t : ℂ)*SpectralTest.lowTest T (t : ℂ))).mul h₁).mul h₂)

lemma exists_density_bound : ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T y₁ y₂ t : ℝ), 1 ≤ T → 0 < y₁ → 0 < y₂ →
      ‖density χ T y₁ y₂ t‖ ≤ (C/T^2)*PlusCoshAmplitude.gaussianHeight T 3 t := by
  let C₁ := CoupledPlusInterior.weightConstant 1 (by norm_num) 0
  let C₂ := CoupledPlusInterior.weightConstant 2 (by norm_num) 0
  have hC₁ : 0 < C₁ := CoupledPlusInterior.weightConstant_pos 1 (by norm_num) 0
  have hC₂ : 0 < C₂ := CoupledPlusInterior.weightConstant_pos 2 (by norm_num) 0
  refine ⟨C₁*C₂,mul_pos hC₁ hC₂,?_⟩
  intro q χ T y₁ y₂ t hT hy₁ hy₂
  have hT0 : 0 < T := by linarith
  have h₁ := CoupledPlusInterior.normalized_weight_le χ 1 (by norm_num) 0 t hy₁
  have h₂ := CoupledPlusInterior.normalized_weight_le χ 2 (by norm_num) 0 t hy₂
  simp only [pow_zero,one_mul,iteratedDeriv_zero] at h₁ h₂
  have hp : |t| *(t^2+1/4) ≤ (1+|t|)^3 := by nlinarith [abs_nonneg t,sq_abs t,sq_nonneg t]
  rw [density,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,SpectralTest.norm_lowTest_real]
  calc
    _ ≤ |t| *(Real.exp (-(t/T)^2)*(t^2+1/4)/T^2)*C₁*C₂ := by gcongr
    _ = (C₁*C₂/T^2)*Real.exp (-(t/T)^2)*(|t| *(t^2+1/4)) := by ring
    _ ≤ (C₁*C₂/T^2)*Real.exp (-(t/T)^2)*(1+|t|)^3 := by gcongr
    _ = _ := by unfold PlusCoshAmplitude.gaussianHeight; ring

lemma integrable_density {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : Integrable (density χ T y₁ y₂) := by
  obtain ⟨C,hC,hb⟩ := exists_density_bound
  obtain ⟨M,hM,hi⟩ := PlusCoshAmplitude.exists_gaussianHeight_moment 3
  exact ((hi T hT).1.const_mul (C/T^2)).mono' (continuous_density χ T hy₁ hy₂).aestronglyMeasurable
    (Eventually.of_forall (fun t => hb χ T y₁ y₂ t hT hy₁ hy₂))

lemma integrable_exp_cosh {η : ℝ} (hη : 0 < η) : Integrable (fun u : ℝ => Real.exp (-η*Real.cosh u)) := by
  have hi := (BesselK.integrable_integrand (0 : ℂ) hη).norm
  simpa only [BesselK.norm_integrand,Complex.zero_re,zero_mul,add_zero] using hi

/-- Joint integrand for the absolutely convergent Abel regularization. -/
def joint {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ η x t u : ℝ) : ℂ :=
  density χ T y₁ y₂ t*(Real.tanh (Real.pi*t) : ℂ)*
    ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u)*Real.cos (2*t*u) : ℝ) : ℂ)

lemma integrable_joint {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ η : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hη : 0 < η) (x : ℝ) :
    Integrable (Function.uncurry (joint χ T y₁ y₂ η x)) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hi := (integrable_density χ hT hy₁ hy₂).norm.mul_prod ((integrable_exp_cosh hη).integrableOn (s := Ioi (0 : ℝ)))
  have hc : Continuous (Function.uncurry (joint χ T y₁ y₂ η x)) := by
    unfold Function.uncurry joint
    have ht : Continuous (fun p : ℝ × ℝ => (Real.tanh (Real.pi*p.1) : ℂ)) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      apply Complex.continuous_ofReal.comp
      apply Continuous.div (by fun_prop) (by fun_prop)
      exact fun p => (Real.cosh_pos _).ne'
    exact (((continuous_density χ T hy₁ hy₂).comp continuous_fst).mul ht).mul (by fun_prop)
  apply hi.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    dsimp [Function.uncurry,joint]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ ‖density χ T y₁ y₂ p.1‖*1*(Real.exp (-η*Real.cosh p.2)*1*1) := by
        gcongr
        · exact (Real.abs_tanh_lt_one _).le
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
      _ = _ := by ring)

lemma regularized_fubini {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ η : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hη : 0 < η) (x : ℝ) :
    (∫ u in Ioi (0 : ℝ), ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*
      PlusCoshAmplitude.amplitude χ T y₁ y₂ u) =
      (T : ℂ)⁻¹^2*∫ t : ℝ, density χ T y₁ y₂ t*
        (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ)) := by
  have hs := integral_integral_swap (integrable_joint χ hT hy₁ hy₂ hη x)
  have he (u : ℝ) : ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*
      PlusCoshAmplitude.amplitude χ T y₁ y₂ u = (T : ℂ)⁻¹^2*∫ t : ℝ, joint χ T y₁ y₂ η x t u := by
    rw [PlusCoshAmplitude.amplitude,← integral_const_mul,← integral_const_mul,← integral_const_mul]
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

lemma norm_regularized_tanh_le {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1) (x t : ℝ) :
    ‖BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ)‖ ≤
      4*Real.pi*Real.exp (4*Real.pi*|t|+1+|x|) := by
  have hz₁ : ‖(η : ℂ)+I*(x : ℂ)‖ ≤ 1+|x| := by
    have h := norm_add_le (η : ℂ) (I*(x : ℂ))
    simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη.1] at h
    linarith [hη.2]
  have hz₂ : ‖(η : ℂ)-I*(x : ℂ)‖ ≤ 1+|x| := by
    have h := norm_sub_le (η : ℂ) (I*(x : ℂ))
    simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη.1] at h
    linarith [hη.2]
  have hi (z : ℂ) (hz : ‖z‖ ≤ 1+|x|) :
      ‖BesselSpectralComplex.besseli (I*(2*t : ℝ)) z‖ ≤ Real.exp (4*Real.pi*|t|+1+|x|) ∧
      ‖BesselSpectralComplex.besseli (-(I*(2*t : ℝ))) z‖ ≤ Real.exp (4*Real.pi*|t|+1+|x|) := by
    constructor
    · apply (BesselSpectralComplex.norm_besseli_imaginary_le (2*t) z).trans
      apply Real.exp_le_exp.mpr
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [show -(I*(2*t : ℝ)) = I*((-2*t : ℝ) : ℂ) by push_cast; ring]
      apply (BesselSpectralComplex.norm_besseli_imaginary_le (-2*t) z).trans
      apply Real.exp_le_exp.mpr
      rw [abs_mul,abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
      linarith
  have hc : ‖(Real.pi : ℂ)/(8*I*(Real.cosh (Real.pi*t) : ℂ)^2)‖ ≤ Real.pi := by
    simp only [norm_div,norm_mul,norm_ofNat,norm_I,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,abs_of_pos (Real.cosh_pos _)]
    exact div_le_self Real.pi_pos.le (by nlinarith [Real.one_le_cosh (Real.pi*t),sq_nonneg (Real.cosh (Real.pi*t)-1)])
  rw [BesselSpectralComplex.regularizedCosh_tanh η x t hη.1,norm_mul]
  apply (mul_le_mul hc (norm_add_le _ _) (norm_nonneg _) Real.pi_pos.le).trans
  have hp := norm_sub_le (BesselSpectralComplex.besseli (-(I*(2*t : ℝ))) ((η : ℂ)+I*x))
    (BesselSpectralComplex.besseli (I*(2*t : ℝ)) ((η : ℂ)+I*x))
  have hm := norm_sub_le (BesselSpectralComplex.besseli (-(I*(2*t : ℝ))) ((η : ℂ)-I*x))
    (BesselSpectralComplex.besseli (I*(2*t : ℝ)) ((η : ℂ)-I*x))
  have h₁ := hi _ hz₁
  have h₂ := hi _ hz₂
  nlinarith [Real.pi_pos]

lemma integrable_gaussianHeight_exp_abs {T : ℝ} (hT : 0 < T) (n : ℕ) (R : ℝ) :
    Integrable (fun t : ℝ => PlusCoshAmplitude.gaussianHeight T n t*Real.exp (R*|t|)) := by
  let C : ℝ := Real.exp (((n : ℝ)*T)^2+(R*T)^2)
  have hi := (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(4*T^2))).const_mul C
  apply hi.mono' (by unfold PlusCoshAmplitude.gaussianHeight; fun_prop)
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (PlusCoshAmplitude.gaussianHeight_nonneg _ _ _) (Real.exp_pos _).le)]
  calc
    _ ≤ (Real.exp (((n : ℝ)*T)^2)*Real.exp (-(1/(2*T^2))*t^2))*Real.exp (R*|t|) :=
      mul_le_mul_of_nonneg_right (PlusCoshAmplitude.gaussianHeight_le_gaussian hT n t) (Real.exp_pos _).le
    _ ≤ C*Real.exp (-(1/(4*T^2))*t^2) := by
      dsimp only [C]
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs := sq_nonneg (|t|/(2*T)-R*T)
      have he₁ : (|t|/(2*T))^2 = t^2/(4*T^2) := by rw [div_pow,sq_abs]; ring
      have he₂ : (|t|/(2*T))*(R*T) = R*|t|/2 := by field_simp
      have he₃ : (1/(2*T^2))*t^2 = 2*(t^2/(4*T^2)) := by ring
      have he₄ : (1/(4*T^2))*t^2 = t^2/(4*T^2) := by ring
      rw [neg_mul,neg_mul,he₃,he₄]
      nlinarith

lemma tendsto_regularized_spatial {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (x : ℝ) :
    Tendsto (fun η : ℝ => ∫ u in Ioi (0 : ℝ),
      ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*PlusCoshAmplitude.amplitude χ T y₁ y₂ u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), (Real.cos (x*Real.cosh u) : ℂ)*PlusCoshAmplitude.amplitude χ T y₁ y₂ u)) := by
  have hi := PlusCoshAmplitude.integrableOn_amplitude χ hT hy₁ hy₂
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖PlusCoshAmplitude.amplitude χ T y₁ y₂ u‖)
  · exact Eventually.of_forall (fun η => by
      have hc : Continuous (fun u : ℝ =>
          ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*PlusCoshAmplitude.amplitude χ T y₁ y₂ u) :=
        (by fun_prop : Continuous (fun u : ℝ => ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ))).mul
          (PlusCoshAmplitude.contDiff_amplitude χ hT hy₁ hy₂).continuous
      exact hc.aestronglyMeasurable.restrict)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact Eventually.of_forall (fun u => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-η*Real.cosh u) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 ≤ η from le_of_lt hη)) (Real.cosh_pos u).le)
      calc
        _ ≤ (1*1)*‖PlusCoshAmplitude.amplitude χ T y₁ y₂ u‖ := by gcongr; exact Real.abs_cos_le_one _
        _ = _ := by ring)
  · exact hi.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun η : ℝ =>
        ((Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u) : ℝ) : ℂ)*PlusCoshAmplitude.amplitude χ T y₁ y₂ u) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)

lemma integrable_regularized_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ η : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hη : 0 < η) (x : ℝ) :
    Integrable (fun t : ℝ => density χ T y₁ y₂ t*
      (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ))) := by
  have hi := (integrable_joint χ hT hy₁ hy₂ hη x).integral_prod_left
  apply hi.congr
  filter_upwards [] with t
  simp only [Function.uncurry,joint,integral_const_mul,BesselSpectralComplex.regularizedCosh]
  ring

lemma tendsto_regularized_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ x : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Tendsto (fun η : ℝ => ∫ t : ℝ, density χ T y₁ y₂ t*
      (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t) : ℂ))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, density χ T y₁ y₂ t*((Real.pi : ℂ)/(4*I*(Real.cosh (Real.pi*t) : ℂ))*
        (BesselJ.J (-(I*(2*t : ℝ))) x-BesselJ.J (I*(2*t : ℝ)) x)))) := by
  obtain ⟨C,hC,hb⟩ := exists_density_bound
  have hT0 : 0 < T := by linarith
  let D := (C/T^2)*(4*Real.pi*Real.exp (1+|x|))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => D*(PlusCoshAmplitude.gaussianHeight T 3 t*Real.exp (4*Real.pi*|t|)))
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (integrable_regularized_spectral χ hT hy₁ hy₂ hη x).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with η hη hη'
    exact Eventually.of_forall (fun t => by
      rw [norm_mul]
      calc
        _ ≤ ((C/T^2)*PlusCoshAmplitude.gaussianHeight T 3 t)*(4*Real.pi*Real.exp (4*Real.pi*|t|+1+|x|)) :=
          mul_le_mul (hb χ T y₁ y₂ t hT hy₁ hy₂) (norm_regularized_tanh_le ⟨hη,hη'.le⟩ x t) (norm_nonneg _) (by
            apply mul_nonneg (by positivity) (PlusCoshAmplitude.gaussianHeight_nonneg _ _ _))
        _ = _ := by
          rw [show 4*Real.pi*|t|+1+|x| = (1+|x|)+4*Real.pi*|t| by ring,Real.exp_add]
          dsimp [D]
          ring)
  · exact (integrable_gaussianHeight_exp_abs hT0 3 (4*Real.pi)).const_mul D
  · exact Eventually.of_forall (fun t => (BesselSpectralComplex.tendsto_regularizedCosh_tanh t hx).const_mul _)

lemma density_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ t : ℝ) :
    density χ T y₁ y₂ (-t) = -density χ T y₁ y₂ t := by
  have hw (j : ℕ) (y : ℝ) : GL2AFEWeight.weight χ j (-t) y = GL2AFEWeight.weight χ j t y := by
    rw [← GL2ComplexWeight.weight_real,Complex.ofReal_neg,GL2ComplexWeight.weight_neg,GL2ComplexWeight.weight_real]
  simp only [density,Complex.ofReal_neg,SpectralTest.lowTest_even,hw,neg_mul]

lemma integrand_eq_density {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x t : ℝ) :
    CoupledPlusInterior.integrand χ T y₁ y₂ x t =
      density χ T y₁ y₂ t*(BesselJ.J (I*(2*t : ℝ)) x/(Real.cosh (Real.pi*t) : ℂ)) := by
  unfold CoupledPlusInterior.integrand PlusBesselTransform.kernel density
  ring

lemma integrand_neg_eq_density {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x t : ℝ) :
    CoupledPlusInterior.integrand χ T y₁ y₂ x (-t) =
      -density χ T y₁ y₂ t*(BesselJ.J (-(I*(2*t : ℝ))) x/(Real.cosh (Real.pi*t) : ℂ)) := by
  rw [integrand_eq_density,density_neg]
  simp only [mul_neg,Real.cosh_neg,Complex.ofReal_neg]

lemma limit_integral_eq_transform {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ x : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    (∫ t : ℝ, density χ T y₁ y₂ t*((Real.pi : ℂ)/(4*I*(Real.cosh (Real.pi*t) : ℂ))*
      (BesselJ.J (-(I*(2*t : ℝ))) x-BesselJ.J (I*(2*t : ℝ)) x))) =
      ((Real.pi : ℂ)/4)*CoupledPlusInterior.transform χ T y₁ y₂ x := by
  have hi : Integrable (CoupledPlusInterior.integrand χ T y₁ y₂ x) := by
    have he : CoupledPlusInterior.realJetIntegrand χ 0 0 T y₁ y₂ x = CoupledPlusInterior.integrand χ T y₁ y₂ x := by
      funext t
      simp only [CoupledPlusInterior.realJetIntegrand,iteratedDeriv_zero,CoupledPlusInterior.integrand]
    rw [← he]
    exact CoupledPlusInterior.integrable_realJetIntegrand χ 0 0 hT hx hy₁ hy₂
  have he (t : ℝ) : density χ T y₁ y₂ t*((Real.pi : ℂ)/(4*I*(Real.cosh (Real.pi*t) : ℂ))*
      (BesselJ.J (-(I*(2*t : ℝ))) x-BesselJ.J (I*(2*t : ℝ)) x)) =
      ((Real.pi : ℂ)*I/4)*(CoupledPlusInterior.integrand χ T y₁ y₂ x (-t)+CoupledPlusInterior.integrand χ T y₁ y₂ x t) := by
    rw [integrand_neg_eq_density,integrand_eq_density]
    have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
    field_simp
    ring_nf
    simp [I_sq,sub_eq_add_neg]
  simp_rw [he]
  rw [integral_const_mul,integral_add hi.comp_neg hi,integral_neg_eq_self,CoupledPlusInterior.transform]
  ring

/-- The actual coupled plus transform in the full-real, positive-2I convention. -/
theorem transform_eq_cosh {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ x : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    CoupledPlusInterior.transform χ T y₁ y₂ x =
      (4/(Real.pi : ℂ))*(T : ℂ)^2*∫ u in Ioi (0 : ℝ),
        (Real.cos (x*Real.cosh u) : ℂ)*PlusCoshAmplitude.amplitude χ T y₁ y₂ u := by
  have hs := (tendsto_regularized_spectral χ hT hy₁ hy₂ hx).const_mul ((T : ℂ)⁻¹^2)
  have hv := tendsto_regularized_spatial χ hT hy₁ hy₂ x
  have he := tendsto_nhds_unique hv (hs.congr' (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (regularized_fubini χ hT hy₁ hy₂ hη x).symm))
  rw [limit_integral_eq_transform χ hT hy₁ hy₂ hx] at he
  rw [he]
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith : T ≠ 0)
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end DirichletWeylBound.PlusCoshRepresentation
