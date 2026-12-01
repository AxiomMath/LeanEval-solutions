module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhSpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped Topology
namespace DirichletWeylBound.AdmissibleShortSinhRepresentation
open AdmissibleShortCoshRepresentation (density continuous_density integrable_density)
open AdmissibleShortSinhSpectral (transform integrand)
open BesselSinhRegularized BesselSinhSpectralBound

lemma kernel_bound (θ x τ u : ℝ) : |kernel θ x τ u|≤Real.exp (-x*Real.cos θ*Real.cosh u) := by
  rw [kernel,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-x*Real.cos θ*Real.cosh u)*1*1 := by gcongr <;> exact Real.abs_cos_le_one _
    _ = _ := by ring

def joint {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ θ x t u : ℝ) : ℂ :=
  density χ T Δ y₁ y₂ t*(Real.tanh (Real.pi*t) : ℂ)*(kernel θ x (2*t) u : ℂ)

def spatialFactor (θ x u : ℝ) : ℂ :=
  (Real.exp (-x*Real.cos θ*Real.cosh u)*Real.cos (x*Real.sin θ*Real.sinh u) : ℝ)

lemma integrable_joint {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ θ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) :
    Integrable (Function.uncurry (joint χ T Δ y₁ y₂ θ x)) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hz := BesselKOrderDecay.integrable_zero_kernel (mul_pos hx (BesselKOrderDecay.cos_pos hθ hθ'))
  have hi := (integrable_density χ hΔ hDT hy₁ hy₂).norm.mul_prod (hz.integrableOn (s := Ioi (0 : ℝ)))
  have hc : Continuous (Function.uncurry (joint χ T Δ y₁ y₂ θ x)) := by
    unfold Function.uncurry joint kernel
    have hd : Continuous (fun p : ℝ × ℝ => density χ T Δ y₁ y₂ p.1) :=
      (continuous_density χ T Δ hy₁ hy₂).comp continuous_fst
    have ht : Continuous (fun p : ℝ × ℝ => (Real.tanh (Real.pi*p.1) : ℂ)) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      apply Complex.continuous_ofReal.comp
      exact Continuous.div (by fun_prop) (by fun_prop) (fun p => (Real.cosh_pos _).ne')
    exact (hd.mul ht).mul (by fun_prop)
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards [] with p
  change ‖density χ T Δ y₁ y₂ p.1*(Real.tanh (Real.pi*p.1) : ℂ)*(kernel θ x (2*p.1) p.2 : ℂ)‖≤_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ ‖density χ T Δ y₁ y₂ p.1‖*1*Real.exp (-x*Real.cos θ*Real.cosh p.2) := by
      gcongr
      · exact (Real.abs_tanh_lt_one _).le
      · exact kernel_bound θ x (2*p.1) p.2
    _ = _ := by rw [mul_one]; congr 2; ring

/-- Genuine regularized Fubini against the original short spectral density. -/
lemma regularized_fubini {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ θ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) :
    (∫ u in Ioi (0 : ℝ), spatialFactor θ x u*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u)=
      ((Δ : ℂ)*(T : ℂ))⁻¹*∫ t : ℝ, density χ T Δ y₁ y₂ t*multiplier θ x t := by
  have hs := integral_integral_swap (integrable_joint χ hΔ hDT hy₁ hy₂ hx hθ hθ')
  have he (u : ℝ) : spatialFactor θ x u*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u=
      ((Δ : ℂ)*(T : ℂ))⁻¹*∫ t : ℝ, joint χ T Δ y₁ y₂ θ x t u := by
    rw [AdmissibleShortCoshAmplitude.amplitude,←integral_const_mul,←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [joint,density,spatialFactor,kernel]
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul,←hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  dsimp only [joint]
  rw [integral_const_mul]
  change density χ T Δ y₁ y₂ t*(Real.tanh (Real.pi*t) : ℂ)*regularized θ x (2*t)=_
  rw [regularized_eq (2*t) hx hθ hθ',multiplier]
  ring

lemma tendsto_spatial {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    Tendsto (fun θ : ℝ => ∫ u in Ioi (0 : ℝ), spatialFactor θ x u*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u)
      (𝓝[<] (Real.pi/2)) (𝓝 (∫ u in Ioi (0 : ℝ), (Real.cos (x*Real.sinh u) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u)) := by
  have hi := AdmissibleShortCoshAmplitude.integrableOn_amplitude χ hΔ hDT hy₁ hy₂
  have ha := (AdmissibleShortCoshAmplitude.contDiff_amplitude χ hΔ hDT hy₁ hy₂).continuous
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u‖)
  · exact Eventually.of_forall (fun θ => ((by unfold spatialFactor; fun_prop : Continuous (spatialFactor θ x)).mul ha).aestronglyMeasurable.restrict)
  · filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by positivity : (0 : ℝ)<Real.pi/2)).filter_mono nhdsWithin_le_nhds] with θ hθ hθ0
    exact Eventually.of_forall (fun u => by
      rw [norm_mul,spatialFactor,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-x*Real.cos θ*Real.cosh u)≤1 := Real.exp_le_one_iff.mpr (by
        have hc := (BesselKOrderDecay.cos_pos hθ0.le hθ).le
        nlinarith [mul_nonneg (mul_nonneg hx.le hc) (Real.cosh_pos u).le])
      calc
        _ ≤ (1*1)*‖AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u‖ := by gcongr; exact Real.abs_cos_le_one _
        _ = _ := by ring)
  · exact hi.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun θ : ℝ => spatialFactor θ x u*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u) := by unfold spatialFactor; fun_prop
      simpa only [spatialFactor,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,zero_mul,Real.exp_zero,one_mul,mul_one] using (hc.tendsto (Real.pi/2)).mono_left (nhdsWithin_le_nhds (s := Iio (Real.pi/2))))

/-- Exact original MINUS transform on the positive spatial half-axis. -/
theorem transform_eq_sinh_half {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    transform χ T Δ y₁ y₂ x=(2/(Real.pi : ℂ))*(Δ : ℂ)*(T : ℂ)*∫ u in Ioi (0 : ℝ),
      (Real.cos (x*Real.sinh u) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u := by
  have hs := (AdmissibleShortSinhSpectral.tendsto_spectral χ hΔ hDT hy₁ hy₂ hx).const_mul (((Δ : ℂ)*(T : ℂ))⁻¹)
  have hv := tendsto_spatial χ hΔ hDT hy₁ hy₂ hx
  have he := tendsto_nhds_unique hv (hs.congr' (by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by positivity : (0 : ℝ)<Real.pi/2)).filter_mono nhdsWithin_le_nhds] with θ hθ hθ0
    exact (regularized_fubini χ hΔ hDT hy₁ hy₂ hx hθ0.le hθ).symm))
  rw [he,transform]
  have hT0 : (T : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by linarith : T≠0)
  have hD0 : (Δ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by linarith : Δ≠0)
  field_simp

lemma integrable_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    Integrable (AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortCoshAmplitude.exists_jet_schwartz 2 0 0 0
  apply (ShortSmallTail.integrable_kernel.const_mul C).mono'
    (AdmissibleShortCoshAmplitude.contDiff_amplitude χ hΔ hDT hy₁ hy₂).continuous.aestronglyMeasurable
  filter_upwards [] with u
  rw [AdmissibleShortCoshAmplitude.amplitude_eq_jet χ hΔ hDT hy₁ hy₂]
  simpa only [pow_zero,mul_one,ShortSmallTail.kernel,div_eq_mul_inv,one_mul] using hc χ T Δ y₁ y₂ u hΔ hDT hy₁ hy₂

lemma integrable_cosine_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x : ℝ) :
    Integrable (fun u : ℝ => (Real.cos (x*Real.sinh u) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u) := by
  have ha := (AdmissibleShortCoshAmplitude.contDiff_amplitude χ hΔ hDT hy₁ hy₂).continuous
  apply (integrable_amplitude χ hΔ hDT hy₁ hy₂).norm.mono'
    ((by fun_prop : Continuous (fun u : ℝ => (Real.cos (x*Real.sinh u) : ℂ))).mul ha).aestronglyMeasurable
  filter_upwards [] with u
  change ‖(Real.cos (x*Real.sinh u) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- Exact full-real sinh-phase representation of the literal original short MINUS transform. -/
theorem transform_eq_sinh {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    transform χ T Δ y₁ y₂ x=(1/(Real.pi : ℂ))*(Δ : ℂ)*(T : ℂ)*∫ u : ℝ,
      (Real.cos (x*Real.sinh u) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u := by
  let f : ℝ → ℂ := fun u => (Real.cos (x*Real.sinh u) : ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ u
  have he : ∀ u, f (-u)=f u := by
    intro u
    simp only [f,AdmissibleShortCoshAmplitude.amplitude,Real.sinh_neg,mul_neg,Real.cos_neg]
  have h := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at h
  rw [show (fun u => f (-u))=f from funext he] at h
  have hi := integrable_cosine_amplitude χ hΔ hDT hy₁ hy₂ x
  have ha := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  change (∫ u in Iic (0 : ℝ), f u)+(∫ u in Ioi (0 : ℝ), f u)=∫ u : ℝ, f u at ha
  rw [←h] at ha
  rw [transform_eq_sinh_half χ hΔ hDT hy₁ hy₂ hx]
  change (2/(Real.pi : ℂ))*(Δ : ℂ)*(T : ℂ)*(∫ u in Ioi (0 : ℝ), f u)=_
  rw [←ha]
  ring

end DirichletWeylBound.AdmissibleShortSinhRepresentation
