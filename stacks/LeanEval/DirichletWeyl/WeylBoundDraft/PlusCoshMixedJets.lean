module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PlusCoshMixedJets

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff

/-- Actual differentiated real-axis density, without scaled-y multipliers. -/
def realIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T y₁ y₂ v t : ℝ) : ℂ :=
  ((-2*((t : ℂ)*I))^j*PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)*Complex.exp (-2*((t : ℂ)*I)*(v : ℂ)))*
    iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁*iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂

def realJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T y₁ y₂ v : ℝ) : ℂ :=
  ∫ t : ℝ, realIntegrand χ j l m T y₁ y₂ v t

lemma scaled_realIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v t : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*realIntegrand χ j l m T y₁ y₂ v t =
      PlusCoshAmplitude.spectral χ j l m T y₁ y₂ v ((t : ℂ)*I) := by
  have ht : -I*((t : ℂ)*I) = (t : ℂ) := by ring_nf; simp [I_sq]
  simp only [realIntegrand,PlusCoshAmplitude.spectral,ht,
    GL2ComplexWeight.scaledJet_real χ 1 (by norm_num) l t hy₁,
    GL2ComplexWeight.scaledJet_real χ 2 (by norm_num) m t hy₂]
  ring

lemma scaled_realJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*realJet χ j l m T y₁ y₂ v = PlusCoshAmplitude.jet χ j l m T y₁ y₂ v := by
  simp only [realJet,PlusCoshAmplitude.jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (fun t => scaled_realIntegrand χ j l m T v t hy₁ hy₂))

lemma realIntegrand_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v t : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    realIntegrand χ j l m T y₁ y₂ v t =
      PlusCoshAmplitude.spectral χ j l m T y₁ y₂ v ((t : ℂ)*I)/((y₁ : ℂ)^l*(y₂ : ℂ)^m) := by
  rw [← scaled_realIntegrand χ j l m T v t hy₁ hy₂]
  have h₁ := Complex.ofReal_ne_zero.mpr hy₁.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr hy₂.ne'
  field_simp

lemma continuous_realIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    Continuous (realIntegrand χ j l m T y₁ y₂ v) := by
  simp_rw [show realIntegrand χ j l m T y₁ y₂ v = fun t : ℝ =>
    PlusCoshAmplitude.spectral χ j l m T y₁ y₂ v ((t : ℂ)*I)/((y₁ : ℂ)^l*(y₂ : ℂ)^m) from
    funext (fun t => realIntegrand_eq χ j l m T v t hy₁ hy₂)]
  exact (PlusCoshAmplitude.continuous_spectral_line χ j l m T v hy₁ hy₂).div_const _

lemma integrable_realIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    Integrable (realIntegrand χ j l m T y₁ y₂ v) := by
  simp_rw [show realIntegrand χ j l m T y₁ y₂ v = fun t : ℝ =>
    PlusCoshAmplitude.spectral χ j l m T y₁ y₂ v ((t : ℂ)*I)/((y₁ : ℂ)^l*(y₂ : ℂ)^m) from
    funext (fun t => realIntegrand_eq χ j l m T v t hy₁ hy₂)]
  exact (PlusCoshAmplitude.integrable_spectral_line χ j l m hT hy₁ hy₂ v).div_const _

lemma exists_local_bound (j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T v b c y₁ y₂ t : ℝ),
    1 ≤ T → 0 < b → 0 < c → b ≤ y₁ → c ≤ y₂ →
      ‖realIntegrand χ j l m T y₁ y₂ v t‖ ≤
        (C/T^4/(b^l*c^m))*PlusCoshAmplitude.gaussianHeight T (j+3) t := by
  obtain ⟨C,hC,hb⟩ := PlusCoshAmplitude.exists_spectral_bound j l m
  refine ⟨C,hC,?_⟩
  intro q χ T v b c y₁ y₂ t hT hb0 hc0 hy₁ hy₂
  have hy₁0 := hb0.trans_le hy₁
  have hy₂0 := hc0.trans_le hy₂
  have hs := hb χ T y₁ y₂ v 0 t hT hy₁0 hy₂0 ⟨le_rfl,by norm_num⟩
  simp only [Complex.ofReal_zero,zero_add,mul_zero,zero_mul,Real.exp_zero,mul_one] at hs
  rw [← scaled_realIntegrand χ j l m T v t hy₁0 hy₂0] at hs
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy₁0,abs_of_pos hy₂0] at hs
  have hm : b^l*c^m*‖realIntegrand χ j l m T y₁ y₂ v t‖ ≤
      y₁^l*y₂^m*‖realIntegrand χ j l m T y₁ y₂ v t‖ := by gcongr
  have hh := hm.trans hs
  rw [show (C/T^4/(b^l*c^m))*PlusCoshAmplitude.gaussianHeight T (j+3) t =
    ((C/T^4)*PlusCoshAmplitude.gaussianHeight T (j+3) t)/(b^l*c^m) by ring]
  exact (le_div_iff₀ (mul_pos (pow_pos hb0 l) (pow_pos hc0 m))).mpr (by simpa only [PlusCoshAmplitude.gaussianHeight,mul_comm] using hh)

lemma hasDerivAt_realIntegrand_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v t y₂ : ℝ) {y₁ : ℝ} (hy₁ : 0 < y₁) :
    HasDerivAt (fun y₁ => realIntegrand χ j l m T y₁ y₂ v t)
      (realIntegrand χ j (l+1) m T y₁ y₂ v t) y₁ :=
  ((CoupledPlusInterior.hasDerivAt_weight_deriv χ 1 (by norm_num) l t hy₁).const_mul _).mul_const _

lemma hasDerivAt_realIntegrand_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v t y₁ : ℝ) {y₂ : ℝ} (hy₂ : 0 < y₂) :
    HasDerivAt (fun y₂ => realIntegrand χ j l m T y₁ y₂ v t)
      (realIntegrand χ j l (m+1) T y₁ y₂ v t) y₂ :=
  (CoupledPlusInterior.hasDerivAt_weight_deriv χ 2 (by norm_num) m t hy₂).const_mul _

lemma hasDerivAt_realJet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    HasDerivAt (fun y₁ => realJet χ j l m T y₁ y₂ v) (realJet χ j (l+1) m T y₁ y₂ v) y₁ := by
  obtain ⟨C,hC,hb⟩ := exists_local_bound j (l+1) m
  obtain ⟨M,hM,hi⟩ := PlusCoshAmplitude.exists_gaussianHeight_moment (j+3)
  have hn : Ioi (y₁/2) ∈ 𝓝 y₁ := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ z in 𝓝 y₁, AEStronglyMeasurable (realIntegrand χ j l m T z y₂ v) volume := by
    filter_upwards [hn] with z hz
    exact (continuous_realIntegrand χ j l m T v (by simp only [mem_Ioi] at hz; linarith) hy₂).aestronglyMeasurable
  have hb' : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₁/2), ‖realIntegrand χ j (l+1) m T z y₂ v t‖ ≤
      (C/T^4/((y₁/2)^(l+1)*y₂^m))*PlusCoshAmplitude.gaussianHeight T (j+3) t :=
    Eventually.of_forall (fun t z hz => hb χ T v (y₁/2) y₂ z y₂ t hT (by positivity) hy₂ hz.le le_rfl)
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₁/2), HasDerivAt (fun y₁ => realIntegrand χ j l m T y₁ y₂ v t)
      (realIntegrand χ j (l+1) m T z y₂ v t) z :=
    Eventually.of_forall (fun t z hz => hasDerivAt_realIntegrand_y1 χ j l m T v t y₂ (by simp only [mem_Ioi] at hz; linarith))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm (integrable_realIntegrand χ j l m hT hy₁ hy₂ v)
    (continuous_realIntegrand χ j (l+1) m T v hy₁ hy₂).aestronglyMeasurable hb'
    ((hi T hT).1.const_mul _) hd).2

lemma hasDerivAt_realJet_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    HasDerivAt (fun y₂ => realJet χ j l m T y₁ y₂ v) (realJet χ j l (m+1) T y₁ y₂ v) y₂ := by
  obtain ⟨C,hC,hb⟩ := exists_local_bound j l (m+1)
  obtain ⟨M,hM,hi⟩ := PlusCoshAmplitude.exists_gaussianHeight_moment (j+3)
  have hn : Ioi (y₂/2) ∈ 𝓝 y₂ := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ z in 𝓝 y₂, AEStronglyMeasurable (realIntegrand χ j l m T y₁ z v) volume := by
    filter_upwards [hn] with z hz
    exact (continuous_realIntegrand χ j l m T v hy₁ (by simp only [mem_Ioi] at hz; linarith)).aestronglyMeasurable
  have hb' : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₂/2), ‖realIntegrand χ j l (m+1) T y₁ z v t‖ ≤
      (C/T^4/(y₁^l*(y₂/2)^(m+1)))*PlusCoshAmplitude.gaussianHeight T (j+3) t :=
    Eventually.of_forall (fun t z hz => hb χ T v y₁ (y₂/2) y₁ z t hT hy₁ (by positivity) le_rfl hz.le)
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₂/2), HasDerivAt (fun y₂ => realIntegrand χ j l m T y₁ y₂ v t)
      (realIntegrand χ j l (m+1) T y₁ z v t) z :=
    Eventually.of_forall (fun t z hz => hasDerivAt_realIntegrand_y2 χ j l m T v t y₁ (by simp only [mem_Ioi] at hz; linarith))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm (integrable_realIntegrand χ j l m hT hy₁ hy₂ v)
    (continuous_realIntegrand χ j l (m+1) T v hy₁ hy₂).aestronglyMeasurable hb'
    ((hi T hT).1.const_mul _) hd).2

lemma realJet_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    realJet χ j l m T y₁ y₂ v = PlusCoshAmplitude.jet χ j l m T y₁ y₂ v/((y₁ : ℂ)^l*(y₂ : ℂ)^m) := by
  rw [← scaled_realJet χ j l m T v hy₁ hy₂]
  have h₁ := Complex.ofReal_ne_zero.mpr hy₁.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr hy₂.ne'
  field_simp

lemma hasDerivAt_realJet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    HasDerivAt (fun v => realJet χ j l m T y₁ y₂ v) (realJet χ (j+1) l m T y₁ y₂ v) v := by
  simp_rw [show (fun v => realJet χ j l m T y₁ y₂ v) = fun v =>
      PlusCoshAmplitude.jet χ j l m T y₁ y₂ v/((y₁ : ℂ)^l*(y₂ : ℂ)^m) from
      funext (fun v => realJet_eq χ j l m T v hy₁ hy₂),realJet_eq χ (j+1) l m T v hy₁ hy₂]
  exact (PlusCoshAmplitude.hasDerivAt_jet_v χ j l m hT hy₁ hy₂ v).div_const _

lemma iteratedDeriv_realJet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv j (fun v => realJet χ 0 l m T y₁ y₂ v) = fun v => realJet χ j l m T y₁ y₂ v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun v => (hasDerivAt_realJet_v χ j l m hT hy₁ hy₂ v).deriv)

lemma amplitude_eq_realJet {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    PlusCoshAmplitude.amplitude χ T y₁ y₂ v = realJet χ 0 0 0 T y₁ y₂ v := by
  rw [PlusCoshAmplitude.amplitude_eq_jet χ hT hy₁ hy₂,realJet_eq χ 0 0 0 T v hy₁ hy₂]
  simp only [pow_zero,mul_one,div_one]

lemma iteratedDeriv_realJet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    iteratedDeriv l (fun y₁ => realJet χ j 0 m T y₁ y₂ v) y₁ = realJet χ j l m T y₁ y₂ v :=
  CoupledPlusInterior.iteratedDeriv_sequence (fun l y₁ => realJet χ j l m T y₁ y₂ v)
    (fun l _ hy₁ => hasDerivAt_realJet_y1 χ j l m hT hy₁ hy₂ v) l hy₁

lemma iteratedDeriv_realJet_mixed {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ => realJet χ j 0 0 T y₁ y₂ v) y₁) y₂ =
      realJet χ j l m T y₁ y₂ v := by
  have he : (fun y₂ => iteratedDeriv l (fun y₁ => realJet χ j 0 0 T y₁ y₂ v) y₁) =ᶠ[𝓝 y₂]
      fun y₂ => realJet χ j l 0 T y₁ y₂ v := by
    filter_upwards [Ioi_mem_nhds hy₂] with z hz
    exact iteratedDeriv_realJet_y1 χ j l 0 hT hy₁ hz v
  rw [he.iteratedDeriv_eq]
  exact CoupledPlusInterior.iteratedDeriv_sequence (fun m y₂ => realJet χ j l m T y₁ y₂ v)
    (fun m y₂ hy₂ => hasDerivAt_realJet_y2 χ j l m hT hy₁ hy₂ v) m hy₂

lemma iteratedDeriv_amplitude_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (l : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    iteratedDeriv l (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) y₁ = realJet χ 0 l 0 T y₁ y₂ v := by
  have he : (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) =ᶠ[𝓝 y₁] fun y₁ => realJet χ 0 0 0 T y₁ y₂ v := by
    filter_upwards [Ioi_mem_nhds hy₁] with z hz
    exact amplitude_eq_realJet χ hT hz hy₂ v
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_realJet_y1 χ 0 l 0 hT hy₁ hy₂ v

lemma iteratedDeriv_amplitude_y {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) y₁) y₂ =
      realJet χ 0 l m T y₁ y₂ v := by
  have he : (fun y₂ => iteratedDeriv l (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) y₁) =ᶠ[𝓝 y₂]
      fun y₂ => realJet χ 0 l 0 T y₁ y₂ v := by
    filter_upwards [Ioi_mem_nhds hy₂] with z hz
    exact iteratedDeriv_amplitude_y1 χ l hT hy₁ hz v
  rw [he.iteratedDeriv_eq]
  exact CoupledPlusInterior.iteratedDeriv_sequence (fun m y₂ => realJet χ 0 l m T y₁ y₂ v)
    (fun m y₂ hy₂ => hasDerivAt_realJet_y2 χ 0 l m hT hy₁ hy₂ v) m hy₂

/-- The mixed jet is an actual iterated derivative in all three scalar variables. -/
lemma iteratedDeriv_amplitude_mixed {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) y₁) y₂) v = realJet χ j l m T y₁ y₂ v := by
  rw [show (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) y₁) y₂) = fun v => realJet χ 0 l m T y₁ y₂ v from
      funext (fun v => iteratedDeriv_amplitude_y χ l m hT hy₁ hy₂ v),iteratedDeriv_realJet_v χ j l m hT hy₁ hy₂]

lemma normalized_mixed_deriv_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) y₁) y₂) v = PlusCoshAmplitude.jet χ j l m T y₁ y₂ v := by
  rw [iteratedDeriv_amplitude_mixed χ j l m hT hy₁ hy₂,scaled_realJet χ j l m T v hy₁ hy₂]

/-- Uniform Schwartz bounds for the actual normalized mixed-y/v derivatives. -/
theorem exists_mixed_schwartz (A j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ), 1 ≤ T → 0 < y₁ → 0 < y₂ →
      y₁^l*y₂^m*‖iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
        (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) y₁) y₂) v‖ ≤ C*T^j/(1+|v|)^A := by
  obtain ⟨C,hC,hb⟩ := PlusCoshAmplitude.exists_jet_schwartz A j l m
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ v hT hy₁ hy₂
  have h := hb χ T y₁ y₂ v hT hy₁ hy₂
  rw [← normalized_mixed_deriv_eq χ j l m hT hy₁ hy₂ v] at h
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy₁,abs_of_pos hy₂] at h
  exact h

end DirichletWeylBound.PlusCoshMixedJets
