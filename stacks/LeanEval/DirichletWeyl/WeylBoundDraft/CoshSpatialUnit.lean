module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseCoshAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.CoshSpatialUnit
open CoupledPoissonWeight CoupledPoissonDomination RescaledMinusJets

/-- The fixed compact multiplier contains the actual dyadic profile and square-root Bessel factor. -/
def multiplier (u : Space) : ℂ := (DyadicRescale.profile u : ℂ)*(Real.sqrt (2*Real.pi/bessel u) : ℂ)
def weightPair {q : ℕ} (χ : DirichletCharacter ℂ q) (t Y₁ Y₂ : ℝ) (u : Space) : ℂ :=
  GL2AFEWeight.weight χ 1 t (Y₁*first u)*GL2AFEWeight.weight χ 2 t (Y₂*second u)
def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ t : ℝ) (u : Space) : ℂ :=
  PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)*(multiplier u*weightPair χ t Y₁ Y₂ u)
def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ) (u : Space) : ℂ :=
  ∫ t : ℝ, integrand χ T Y₁ Y₂ t u

lemma contDiff_multiplier : ContDiff ℝ ∞ multiplier := by
  have hb (u : Space) : 0<bessel u := zero_lt_one.trans_le (bessel_lower u)
  exact (Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile).mul
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.div contDiff_bessel (fun u => (hb u).ne')).sqrt
      (fun u => (div_pos (by positivity) (hb u)).ne')))

lemma compact_multiplier : HasCompactSupport multiplier := (DyadicRescale.compact_profile.comp_left (show ((0 : ℝ) : ℂ)=0 by simp)).mul_right

lemma contDiff_weightPair {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {Y₁ Y₂ : ℝ}
    (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (weightPair χ t Y₁ Y₂) :=
  (contDiff_weight_comp χ 1 (by norm_num) t hY₁ contDiff_first first_pos).mul
    (contDiff_weight_comp χ 2 (by norm_num) t hY₂ contDiff_second second_pos)

lemma contDiff_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T t : ℝ) {Y₁ Y₂ : ℝ}
    (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (integrand χ T Y₁ Y₂ t) :=
  contDiff_const.mul (contDiff_multiplier.mul (contDiff_weightPair χ t hY₁ hY₂))

lemma multiplier_support : Function.support multiplier ⊆ tsupport DyadicRescale.profile := by
  intro u hu
  apply subset_closure
  intro he
  exact hu (by simp [multiplier,he])

lemma integrand_deriv_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ t : ℝ)
    (k : ℕ) {u : Space} (hu : u ∉ tsupport DyadicRescale.profile) :
    iteratedFDeriv ℝ k (integrand χ T Y₁ Y₂ t) u=0 := by
  have hs : Function.support (integrand χ T Y₁ Y₂ t) ⊆ tsupport DyadicRescale.profile := by
    intro v hv
    apply multiplier_support
    intro he
    exact hv (by simp [integrand,he])
  by_contra hn
  exact hu ((closure_minimal hs isClosed_closure) (support_iteratedFDeriv_subset k hn))

/-- Uniform all-order true spatial jets: only the actual scalar spectral base remains. -/
theorem exists_integrand_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T t Y₁ Y₂ : ℝ), 0<Y₁ → 0<Y₂ →
      ∀ k≤n, ∀ u : Space, ‖iteratedFDeriv ℝ k (integrand χ T Y₁ Y₂ t) u‖≤
        C*‖PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)‖ := by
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
  intro q χ T t Y₁ Y₂ hY₁ hY₂ k hk u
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
    change ‖iteratedFDeriv ℝ k (fun u => PlusCoshAmplitude.spectralBase T ((t : ℂ)*I) • (multiplier u*weightPair χ t Y₁ Y₂ u)) u‖≤_
    rw [iteratedFDeriv_const_smul_apply' ((contDiff_multiplier.mul (contDiff_weightPair χ t hY₁ hY₂)).of_le (by simp)).contDiffAt,norm_smul]
    have hp : 0≤(2 : ℝ)^k := by positivity
    apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    calc
      _ = (2^k*C₀*(2^n*C₁*C₂))*‖PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)‖ := by ring
      _ ≤ _ := by gcongr;norm_num
  · rw [integrand_deriv_zero χ T Y₁ Y₂ t k hu,norm_zero]
    positivity

lemma continuous_spectralBase (T : ℝ) : Continuous (fun t : ℝ => PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)) := by
  simp_rw [PlusCoshAmplitude.spectralBase_real]
  have ht := TriplePhaseCoshAmplitude.continuous_tanhKernel 0
  change Continuous (fun t : ℝ => (T : ℂ)⁻¹^2*(t : ℂ)*TriplePhaseCoshAmplitude.tanhKernel t 0*SpectralTest.lowTest T (t : ℂ))
  exact ((continuous_const.mul Complex.continuous_ofReal).mul ht).mul (by unfold SpectralTest.lowTest;fun_prop)

lemma measurable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) {Y₁ Y₂ : ℝ}
    (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (u : Space) : Measurable (fun t => integrand χ T Y₁ Y₂ t u) := by
  have h₁ := CoupledMinusDerivative.measurable_weight_deriv χ 1 (by norm_num) 0 (mul_pos hY₁ (first_pos u))
  have h₂ := CoupledMinusDerivative.measurable_weight_deriv χ 2 (by norm_num) 0 (mul_pos hY₂ (second_pos u))
  exact (continuous_spectralBase T).measurable.mul (measurable_const.mul (h₁.mul h₂))

lemma exists_spectralBase_mass : ∃ M : ℝ, 0<M ∧ ∀ T : ℝ, 1≤T →
    Integrable (fun t : ℝ => ‖PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)‖) ∧
    (∫ t : ℝ, ‖PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)‖)≤M := by
  obtain ⟨M,hM,hMb⟩ := PlusCoshAmplitude.exists_gaussianHeight_moment 3
  let A : ℝ := 2/Real.cos (Real.pi/4)*Real.exp (1/4)
  have hA : 0<A := by dsimp [A];exact mul_pos (div_pos (by norm_num) PlusCoshAmplitude.cos_quarter_pos) (Real.exp_pos _)
  refine ⟨A*M,mul_pos hA hM,?_⟩
  intro T hT
  have hT0 : 0<T := by linarith
  have hb (t : ℝ) : ‖PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)‖≤
      (A/T^4)*PlusCoshAmplitude.gaussianHeight T 3 t := by
    simpa [A,PlusCoshAmplitude.gaussianHeight] using PlusCoshAmplitude.spectralBase_bound hT (c := 0) ⟨le_rfl,by norm_num⟩ t
  have hi : Integrable (fun t : ℝ => ‖PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)‖) :=
    ((hMb T hT).1.const_mul (A/T^4)).mono' (continuous_spectralBase T).norm.aestronglyMeasurable
      (Eventually.of_forall (fun t => by simpa only [norm_norm] using hb t))
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ t : ℝ, (A/T^4)*PlusCoshAmplitude.gaussianHeight T 3 t := integral_mono hi ((hMb T hT).1.const_mul _) hb
    _ = (A/T^4)*(∫ t : ℝ, PlusCoshAmplitude.gaussianHeight T 3 t) := integral_const_mul _ _
    _ ≤ (A/T^4)*(M*T^(3+1)) := mul_le_mul_of_nonneg_left (hMb T hT).2 (by positivity)
    _ = _ := by norm_num;field_simp

lemma dominated_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : DominatedJets (integrand χ T Y₁ Y₂) := by
  refine ⟨fun k u => (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv _
    (fun u => (measurable_integrand χ T hY₁ hY₂ u).stronglyMeasurable)
    (fun t => contDiff_integrand χ T t hY₁ hY₂) k u).aestronglyMeasurable,?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound k
  obtain ⟨M,hM,hMb⟩ := exists_spectralBase_mass
  exact ⟨fun t => C*‖PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)‖,
    ((hMb T hT).1).const_mul C,fun t u => hb χ T t Y₁ Y₂ hY₁ hY₂ k le_rfl u⟩

lemma contDiff_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (unit χ T Y₁ Y₂) :=
  (RescaledMinusJets.hasFTaylorSeries_integral_of_dominated_jets _ (fun t => contDiff_integrand χ T t hY₁ hY₂)
    (dominated_integrand χ hT hY₁ hY₂).1 (dominated_integrand χ hT hY₁ hY₂).2).contDiff

/-- The complete fixed normalized spatial family has bounded actual full jets of every order. -/
theorem exists_unit_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ), 1≤T → 0<Y₁ → 0<Y₂ →
      ∀ k≤n, ∀ u : Space, ‖iteratedFDeriv ℝ k (unit χ T Y₁ Y₂) u‖≤C := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound n
  obtain ⟨M,hM,hMb⟩ := exists_spectralBase_mass
  refine ⟨C*M,mul_pos hC hM,?_⟩
  intro q χ T Y₁ Y₂ hT hY₁ hY₂ k hk u
  unfold unit
  rw [iteratedFDeriv_integral_of_dominated_jets _ (fun t => contDiff_integrand χ T t hY₁ hY₂)
    (dominated_integrand χ hT hY₁ hY₂)]
  apply (norm_integral_le_of_norm_le ((hMb T hT).1.const_mul C)
    (Eventually.of_forall (fun t => hb χ T t Y₁ Y₂ hY₁ hY₂ k hk u))).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hMb T hT).2 hC.le

lemma unit_eq_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ) (u : Space) :
    unit χ T Y₁ Y₂ u=multiplier u*PlusCoshAmplitude.amplitude χ T (Y₁*first u) (Y₂*second u) 0 := by
  unfold unit integrand weightPair PlusCoshAmplitude.amplitude
  simp only [mul_zero,Real.cos_zero,Complex.ofReal_one,mul_one]
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by dsimp only;rw [PlusCoshAmplitude.spectralBase_real];ring

end DirichletWeylBound.CoshSpatialUnit
