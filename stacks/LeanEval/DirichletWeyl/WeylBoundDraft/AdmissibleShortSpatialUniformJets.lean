module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.AdmissibleShortSpatialUniformJets
open CoupledPoissonWeight CoupledPoissonDomination RescaledMinusJets
open CoshSpatialUnit (weightPair contDiff_weightPair)

/-- Only a scalar spectral factor depends on the cosh variable. -/
def base (T Δ v t : ℝ) : ℂ :=
  AdmissibleShortCoshSpectral.spectralBase T Δ ((t:ℂ)*I)*(Real.cos (2*t*v):ℂ)

def multiplier (u : Space) : ℂ := (DyadicRescale.profile u:ℂ)
def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v t : ℝ) (u : Space) : ℂ :=
  base T Δ v t*(multiplier u*weightPair χ t Y₁ Y₂ u)
def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) (u : Space) : ℂ :=
  ∫ t : ℝ, integrand χ T Δ Y₁ Y₂ v t u

lemma contDiff_multiplier : ContDiff ℝ ∞ multiplier :=
  Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile

lemma continuous_base (T Δ v : ℝ) : Continuous (base T Δ v) := by
  change Continuous (fun t : ℝ => base T Δ v t)
  simp_rw [base,AdmissibleShortCoshSpectral.spectralBase_real]
  have ht := TriplePhaseCoshAmplitude.continuous_tanhKernel 0
  change Continuous (fun t : ℝ => (((Δ:ℂ)*(T:ℂ))⁻¹*(t:ℂ)*
    TriplePhaseCoshAmplitude.tanhKernel t 0*AdmissibleShortTest.test T Δ (t:ℂ))*(Real.cos (2*t*v):ℂ))
  exact ((((continuous_const.mul Complex.continuous_ofReal).mul ht).mul
    (AdmissibleShortTest.continuous_real T Δ)).mul (by fun_prop))

lemma norm_base_le (T Δ v t : ℝ) : ‖base T Δ v t‖ ≤ ‖AdmissibleShortCoshSpectral.spectralBase T Δ ((t:ℂ)*I)‖ := by
  rw [base,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- Uniform mass of the actual corrected spectral base, without a lost T² factor. -/
lemma exists_base_mass : ∃M : ℝ,0<M ∧ ∀T Δ v : ℝ,1≤Δ → Δ≤T →
    Integrable (fun t => ‖base T Δ v t‖) ∧ (∫t : ℝ,‖base T Δ v t‖)≤M := by
  obtain ⟨M,hM,hb⟩ := AdmissibleShortTest.exists_weighted_moment 1
  refine ⟨M,hM,?_⟩
  intro T Δ v hΔ hDT
  have hT0 : 0<T := by linarith
  have hΔ0 : 0<Δ := by linarith
  have hd : 0≤(Δ*T)⁻¹ := by positivity
  have hbound (t : ℝ) : ‖base T Δ v t‖≤(Δ*T)⁻¹*((1+|t|)*‖AdmissibleShortTest.test T Δ (t:ℂ)‖) := by
    apply (norm_base_le T Δ v t).trans
    rw [AdmissibleShortCoshSpectral.spectralBase_real,norm_mul,norm_mul,norm_mul,norm_inv,norm_mul]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT0,abs_of_pos hΔ0]
    have ht := (Real.abs_tanh_lt_one (Real.pi*t)).le
    calc
      _ ≤ ((Δ*T)⁻¹*|t|)*1*‖AdmissibleShortTest.test T Δ (t:ℂ)‖ := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg (AdmissibleShortTest.test T Δ (t:ℂ)),abs_nonneg t]
  have hi := (hb T Δ hΔ hDT).1
  simp only [pow_one] at hi
  have hs : Integrable (fun t => ‖base T Δ v t‖) := (hi.const_mul _).mono'
    (continuous_base T Δ v).norm.aestronglyMeasurable (Eventually.of_forall (fun t => by simpa using hbound t))
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∫t : ℝ,(Δ*T)⁻¹*((1+|t|)*‖AdmissibleShortTest.test T Δ (t:ℂ)‖) := integral_mono hs (hi.const_mul _) hbound
    _ = (Δ*T)⁻¹*(∫t : ℝ,(1+|t|)*‖AdmissibleShortTest.test T Δ (t:ℂ)‖) := integral_const_mul ..
    _ ≤ (Δ*T)⁻¹*(M*Δ*T) := mul_le_mul_of_nonneg_left (by simpa only [pow_one] using (hb T Δ hΔ hDT).2) hd
    _ = M := by field_simp

lemma contDiff_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ v t : ℝ) {Y₁ Y₂ : ℝ}
    (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (integrand χ T Δ Y₁ Y₂ v t) :=
  contDiff_const.mul (contDiff_multiplier.mul (contDiff_weightPair χ t hY₁ hY₂))

lemma integrand_deriv_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v t : ℝ)
    (k : ℕ) {u : Space} (hu : u ∉ tsupport DyadicRescale.profile) :
    iteratedFDeriv ℝ k (integrand χ T Δ Y₁ Y₂ v t) u=0 := by
  have hs : Function.support (integrand χ T Δ Y₁ Y₂ v t) ⊆ tsupport DyadicRescale.profile := by
    intro x hx
    apply subset_closure
    intro he
    exact hx (by simp [integrand,multiplier,he])
  by_contra hn
  exact hu ((closure_minimal hs isClosed_closure) (support_iteratedFDeriv_subset k hn))

theorem exists_integrand_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ v t Y₁ Y₂ : ℝ), 0<Y₁ → 0<Y₂ →
      ∀ k≤n, ∀ u : Space, ‖iteratedFDeriv ℝ k (integrand χ T Δ Y₁ Y₂ v t) u‖≤
        C*‖base T Δ v t‖ := by
  have hK : IsCompact (tsupport DyadicRescale.profile) := DyadicRescale.compact_profile
  obtain ⟨C₀,hC₀,hM⟩ := compact_jet_bound hK contDiff_multiplier n
  obtain ⟨C₁,hC₁,hW₁⟩ := weight_comp_bound hK contDiff_first first_pos (by norm_num : (0 : ℝ)<1/4)
    (fun u _ => coord_lower 0 u) 1 (by norm_num) n
  have hsecond (u : Space) : (1/16 : ℝ)≤second u := by
    change 1/16≤coord 1 u*coord 2 u
    calc
      _ = (1/4 : ℝ)*(1/4) := by norm_num
      _ ≤ _ := mul_le_mul (coord_lower 1 u) (coord_lower 2 u) (by norm_num) (coord_pos 1 u).le
  obtain ⟨C₂,hC₂,hW₂⟩ := weight_comp_bound hK contDiff_second second_pos (by norm_num : (0 : ℝ)<1/16)
    (fun u _ => hsecond u) 2 (by norm_num) n
  refine ⟨2^n*C₀*(2^n*C₁*C₂),by positivity,?_⟩
  intro q χ T Δ v t Y₁ Y₂ hY₁ hY₂ k hk u
  by_cases hu : u ∈ tsupport DyadicRescale.profile
  · have h₁ := contDiff_weight_comp χ 1 (by norm_num) t hY₁ contDiff_first first_pos
    have h₂ := contDiff_weight_comp χ 2 (by norm_num) t hY₂ contDiff_second second_pos
    have hpair (j : ℕ) (hj : j≤n) : ‖iteratedFDeriv ℝ j (weightPair χ t Y₁ Y₂) u‖≤2^n*C₁*C₂ := by
      have h := mul_jet_bound h₁ h₂ j u hC₁.le hC₂.le (p := 1) (e := 1) le_rfl zero_le_one
        (fun i hi => hW₁ q χ t Y₁ hY₁ i (hi.trans hj) u hu)
        (fun i hi => by simpa using hW₂ q χ t Y₂ hY₂ i (hi.trans hj) u hu)
      simp only [one_pow,mul_one] at h
      exact h.trans (by gcongr;norm_num)
    have h := mul_jet_bound contDiff_multiplier (contDiff_weightPair χ t hY₁ hY₂) k u
      (by linarith) (by positivity : 0≤2^n*C₁*C₂) (p := 1) (e := 1) le_rfl zero_le_one
      (fun i hi => hM i (hi.trans hk) u hu) (fun i hi => by simpa using hpair i (hi.trans hk))
    simp only [one_pow,mul_one] at h
    unfold integrand
    change ‖iteratedFDeriv ℝ k (fun u => base T Δ v t • (multiplier u*weightPair χ t Y₁ Y₂ u)) u‖≤_
    rw [iteratedFDeriv_const_smul_apply' ((contDiff_multiplier.mul (contDiff_weightPair χ t hY₁ hY₂)).of_le (by simp)).contDiffAt,norm_smul]
    have hp : 0≤(2 : ℝ)^k := by positivity
    apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    calc
      _ = (2^k*C₀*(2^n*C₁*C₂))*‖base T Δ v t‖ := by ring
      _ ≤ _ := by gcongr;norm_num
  · rw [integrand_deriv_zero χ T Δ Y₁ Y₂ v t k hu,norm_zero]
    positivity

lemma measurable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ v : ℝ) {Y₁ Y₂ : ℝ}
    (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (u : Space) : Measurable (fun t => integrand χ T Δ Y₁ Y₂ v t u) := by
  have h₁ := CoupledMinusDerivative.measurable_weight_deriv χ 1 (by norm_num) 0 (mul_pos hY₁ (first_pos u))
  have h₂ := CoupledMinusDerivative.measurable_weight_deriv χ 2 (by norm_num) 0 (mul_pos hY₂ (second_pos u))
  exact (continuous_base T Δ v).measurable.mul (measurable_const.mul (h₁.mul h₂))

lemma dominated_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (v : ℝ) :
    DominatedJets (integrand χ T Δ Y₁ Y₂ v) := by
  refine ⟨fun k u => (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv _
    (fun u => (measurable_integrand χ T Δ v hY₁ hY₂ u).stronglyMeasurable)
    (fun t => contDiff_integrand χ T Δ v t hY₁ hY₂) k u).aestronglyMeasurable,?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound k
  obtain ⟨M,hM,hMb⟩ := exists_base_mass
  exact ⟨fun t => C*‖base T Δ v t‖,((hMb T Δ v hΔ hDT).1).const_mul C,
    fun t u => hb χ T Δ v t Y₁ Y₂ hY₁ hY₂ k le_rfl u⟩

lemma exists_unit_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ), 1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ →
      ∀ k≤n, ∀ u : Space, ‖iteratedFDeriv ℝ k (unit χ T Δ Y₁ Y₂ v) u‖≤C := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound n
  obtain ⟨M,hM,hMb⟩ := exists_base_mass
  refine ⟨C*M,mul_pos hC hM,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ k hk u
  unfold unit
  rw [iteratedFDeriv_integral_of_dominated_jets _ (fun t => contDiff_integrand χ T Δ v t hY₁ hY₂)
    (dominated_integrand χ hΔ hDT hY₁ hY₂ v)]
  apply (norm_integral_le_of_norm_le ((hMb T Δ v hΔ hDT).1.const_mul C)
    (Eventually.of_forall (fun t => hb χ T Δ v t Y₁ Y₂ hY₁ hY₂ k hk u))).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hMb T Δ v hΔ hDT).2 hC.le

lemma unit_eq_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) :
    unit χ T Δ Y₁ Y₂ v = AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v := by
  funext u
  rw [AdmissibleShortSpatialAmplitude.amplitude_eq]
  by_cases hu : DyadicRescale.profile u=0
  · simp [unit,integrand,multiplier,hu]
  · unfold unit integrand base multiplier weightPair
    simp only [first,second,coord_eq hu,AdmissibleShortCoshSpectral.spectralBase_real,AdmissibleShortCoshAmplitude.amplitude]
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring

/-- Genuine full spatial Frechet jets of the original short amplitude, uniformly in the cosh variable. -/
theorem exists_amplitude_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ), 1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ →
      ∀ k≤n, ∀ u : Space, ‖iteratedFDeriv ℝ k (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) u‖≤C := by
  obtain ⟨C,hC,hb⟩ := exists_unit_bound n
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ k hk u
  rw [← unit_eq_amplitude]
  exact hb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ k hk u

end DirichletWeylBound.AdmissibleShortSpatialUniformJets
