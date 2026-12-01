module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCoshSpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ShortCoshAmplitude
open ShortCoshSpectral CenteredExponentialMoments

/-- Actual paired-sech cosine amplitude with normalization `(Delta*T)^-1`. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ v : ℝ) : ℂ :=
  ((Δ : ℂ)*(T : ℂ))⁻¹*∫ t : ℝ, (t : ℂ)*(Real.tanh (Real.pi*t) : ℂ)*SpectralTest.shortTest T Δ (t : ℂ)*
    GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂*(Real.cos (2*t*v) : ℂ)

def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T Δ y₁ y₂ v : ℝ) : ℂ :=
  VerticalContour.verticalIntegral (spectral χ j l m T Δ y₁ y₂ v) 0

lemma exists_contour_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T Δ y₁ y₂ v : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hv : 0 ≤ v) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ c ∈ Icc (0 : ℝ) (1/4), ∀ t : ℝ, ‖spectral χ j l m T Δ y₁ y₂ v ((c : ℂ)+(t : ℂ)*I)‖ ≤ g t) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_bound j l m
  obtain ⟨M,hM,hi⟩ := exists_paired_moment (j+1)
  have hT : 1 ≤ T := hΔ.trans hΔT
  have hΔ0 : 0 < Δ := by linarith
  have ht := tendsto_paired hT hΔ0 hΔT (j+1)
  refine ⟨fun t => (C/(Δ*T))*paired T Δ (j+1) t,(hi T Δ hT hΔ0 hΔT).1.const_mul _,?_,?_,?_⟩
  · intro c hc t
    apply (hb χ T Δ y₁ y₂ v c t hΔ hΔT hy₁ hy₂ hc).trans
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (paired_nonneg _ _ _ _))
      (Real.exp_le_one_iff.mpr (by nlinarith [hc.1]))
  · simpa only [mul_zero] using ht.1.const_mul (C/(Δ*T))
  · simpa only [mul_zero] using ht.2.const_mul (C/(Δ*T))

lemma jet_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T Δ y₁ y₂ v : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hv : 0 ≤ v) :
    jet χ j l m T Δ y₁ y₂ v = VerticalContour.verticalIntegral (spectral χ j l m T Δ y₁ y₂ v) (1/4) := by
  obtain ⟨g,hg,hb,ht,hbot⟩ := exists_contour_majorant χ j l m hΔ hΔT hy₁ hy₂ hv
  apply VerticalContour.vertical_integral_eq_of_majorant _ _ _ _ g hg _ ht hbot
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] using differentiableOn_spectral χ j l m T v hΔ hy₁ hy₂
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] using hb

lemma exists_jet_bound_nonneg (j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ v : ℝ),
    1 ≤ Δ → Δ ≤ T → 0 < y₁ → 0 < y₂ → 0 ≤ v →
      ‖jet χ j l m T Δ y₁ y₂ v‖ ≤ C*T^j*Real.exp (-v/2) := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_bound j l m
  obtain ⟨M,hM,hi⟩ := exists_paired_moment (j+1)
  refine ⟨C*M,by positivity,fun {q} χ T Δ y₁ y₂ v hΔ hΔT hy₁ hy₂ hv => ?_⟩
  have hT : 1 ≤ T := hΔ.trans hΔT
  have hΔ0 : 0 < Δ := by linarith
  have hT0 : 0 < T := by linarith
  rw [jet_eq_shift χ j l m hΔ hΔT hy₁ hy₂ hv,VerticalContour.verticalIntegral]
  have hh := norm_integral_le_of_norm_le (((hi T Δ hT hΔ0 hΔT).1).const_mul (C/(Δ*T)*Real.exp (-v/2)))
    (Eventually.of_forall (fun t => (hb χ T Δ y₁ y₂ v (1/4) t hΔ hΔT hy₁ hy₂ ⟨by norm_num,le_rfl⟩).trans_eq (by
      rw [show -2*(1/4 : ℝ)*v = -v/2 by ring]
      ring)))
  rw [integral_const_mul] at hh
  calc
    _ ≤ (C/(Δ*T)*Real.exp (-v/2))*(M*Δ*T^(j+1)) :=
      hh.trans (mul_le_mul_of_nonneg_left (hi T Δ hT hΔ0 hΔT).2 (by positivity))
    _ = _ := by rw [pow_succ]; field_simp

lemma continuous_spectral_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v : ℝ) {Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    Continuous (fun t : ℝ => spectral χ j l m T Δ y₁ y₂ v ((t : ℂ)*I)) := by
  apply (differentiableOn_spectral χ j l m T v hΔ hy₁ hy₂).continuousOn.comp_continuous (by fun_prop)
  intro t
  simp

lemma integrable_spectral_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    Integrable (fun t : ℝ => spectral χ j l m T Δ y₁ y₂ v ((t : ℂ)*I)) := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_bound j l m
  obtain ⟨M,hM,hi⟩ := exists_paired_moment (j+1)
  apply ((hi T Δ (hΔ.trans hΔT) (by linarith) hΔT).1.const_mul (C/(Δ*T))).mono'
    (continuous_spectral_line χ j l m T v hΔ hy₁ hy₂).aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    simpa only [Complex.ofReal_zero,zero_add,mul_zero,zero_mul,Real.exp_zero,mul_one]
      using hb χ T Δ y₁ y₂ v 0 t hΔ hΔT hy₁ hy₂ ⟨le_rfl,by norm_num⟩)

lemma hasDerivAt_jet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    HasDerivAt (fun v => jet χ j l m T Δ y₁ y₂ v) (jet χ (j+1) l m T Δ y₁ y₂ v) v := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_bound (j+1) l m
  obtain ⟨M,hM,hi⟩ := exists_paired_moment ((j+1)+1)
  have hm : ∀ᶠ z in 𝓝 v, AEStronglyMeasurable (fun t : ℝ => spectral χ j l m T Δ y₁ y₂ z ((t : ℂ)*I)) volume :=
    Eventually.of_forall (fun z => (continuous_spectral_line χ j l m T z hΔ hy₁ hy₂).aestronglyMeasurable)
  have hb' : ∀ᵐ t : ℝ, ∀ z ∈ (univ : Set ℝ),
      ‖spectral χ (j+1) l m T Δ y₁ y₂ z ((t : ℂ)*I)‖ ≤ (C/(Δ*T))*paired T Δ ((j+1)+1) t := by
    exact Eventually.of_forall (fun t z _ => by
      simpa only [Complex.ofReal_zero,zero_add,mul_zero,zero_mul,Real.exp_zero,mul_one]
        using hb χ T Δ y₁ y₂ z 0 t hΔ hΔT hy₁ hy₂ ⟨le_rfl,by norm_num⟩)
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ (univ : Set ℝ), HasDerivAt
      (fun v : ℝ => spectral χ j l m T Δ y₁ y₂ v ((t : ℂ)*I))
      (spectral χ (j+1) l m T Δ y₁ y₂ z ((t : ℂ)*I)) z :=
    Eventually.of_forall (fun t z _ => hasDerivAt_spectral_v χ j l m T Δ y₁ y₂ z _)
  simpa only [jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (univ_mem : (univ : Set ℝ) ∈ 𝓝 v) hm
      (integrable_spectral_line χ j l m hΔ hΔT hy₁ hy₂ v)
      (continuous_spectral_line χ (j+1) l m T v hΔ hy₁ hy₂).aestronglyMeasurable hb'
      ((hi T Δ (hΔ.trans hΔT) (by linarith) hΔT).1.const_mul (C/(Δ*T))) hd).2

lemma jet_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T Δ y₁ y₂ v : ℝ) :
    jet χ j l m T Δ y₁ y₂ (-v) = (-1 : ℂ)^j*jet χ j l m T Δ y₁ y₂ v := by
  simp only [jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add]
  rw [← integral_neg_eq_self (fun t : ℝ => spectral χ j l m T Δ y₁ y₂ (-v) ((t : ℂ)*I))]
  simp only [Complex.ofReal_neg,neg_mul,spectral_neg,integral_const_mul]

lemma exists_jet_bound (j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ v : ℝ),
    1 ≤ Δ → Δ ≤ T → 0 < y₁ → 0 < y₂ →
      ‖jet χ j l m T Δ y₁ y₂ v‖ ≤ C*T^j*Real.exp (-|v|/2) := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound_nonneg j l m
  refine ⟨C,hC,?_⟩
  intro q χ T Δ y₁ y₂ v hΔ hΔT hy₁ hy₂
  by_cases hv : 0 ≤ v
  · simpa only [abs_of_nonneg hv] using hb χ T Δ y₁ y₂ v hΔ hΔT hy₁ hy₂ hv
  · have h := hb χ T Δ y₁ y₂ (-v) hΔ hΔT hy₁ hy₂ (by linarith)
    rw [jet_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at h
    simpa only [abs_of_neg (lt_of_not_ge hv)] using h

lemma amplitude_eq_jet {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    amplitude χ T Δ y₁ y₂ v = jet χ 0 0 0 T Δ y₁ y₂ v := by
  have hp := integrable_spectral_line χ 0 0 0 hΔ hΔT hy₁ hy₂ v
  have hm := integrable_spectral_line χ 0 0 0 hΔ hΔT hy₁ hy₂ (-v)
  have he : jet χ 0 0 0 T Δ y₁ y₂ v =
      (1/2 : ℂ)*∫ t : ℝ, spectral χ 0 0 0 T Δ y₁ y₂ v ((t : ℂ)*I)+spectral χ 0 0 0 T Δ y₁ y₂ (-v) ((t : ℂ)*I) := by
    rw [integral_add hp hm]
    have hj := jet_neg χ 0 0 0 T Δ y₁ y₂ v
    simp only [jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add,pow_zero,one_mul] at hj ⊢
    rw [hj]
    ring
  rw [he,← integral_const_mul,amplitude,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [spectral_zero_real,spectral_zero_real,Complex.ofReal_cos,Complex.cos]
  push_cast
  have h₁ : -2*((t : ℂ)*I)*(v : ℂ) = ((2 : ℂ)*t*v)*I*(-1) := by ring
  have h₂ : -2*((t : ℂ)*I)*(-(v : ℂ)) = ((2 : ℂ)*t*v)*I := by ring
  rw [h₁,h₂]
  simp only [mul_neg_one]
  ring_nf

lemma iteratedDeriv_jet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv j (fun v => jet χ 0 l m T Δ y₁ y₂ v) = fun v => jet χ j l m T Δ y₁ y₂ v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun v => (hasDerivAt_jet_v χ j l m hΔ hΔT hy₁ hy₂ v).deriv)

lemma iteratedDeriv_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    iteratedDeriv j (amplitude χ T Δ y₁ y₂) v = jet χ j 0 0 T Δ y₁ y₂ v := by
  rw [show amplitude χ T Δ y₁ y₂ = fun v => jet χ 0 0 0 T Δ y₁ y₂ v from funext (amplitude_eq_jet χ hΔ hΔT hy₁ hy₂),iteratedDeriv_jet_v χ j 0 0 hΔ hΔT hy₁ hy₂]

lemma contDiff_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : ContDiff ℝ ∞ (amplitude χ T Δ y₁ y₂) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _ v
  rw [show iteratedDeriv j (amplitude χ T Δ y₁ y₂) = fun v => jet χ j 0 0 T Δ y₁ y₂ v from
    funext (iteratedDeriv_amplitude χ j hΔ hΔT hy₁ hy₂)]
  exact (hasDerivAt_jet_v χ j 0 0 hΔ hΔT hy₁ hy₂ v).differentiableAt

lemma exists_jet_schwartz (A j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ v : ℝ), 1 ≤ Δ → Δ ≤ T → 0 < y₁ → 0 < y₂ →
      ‖jet χ j l m T Δ y₁ y₂ v‖ ≤ C*T^j/(1+|v|)^A := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound j l m
  refine ⟨C*(2^A*(A.factorial : ℝ)*Real.exp (1/2)),by positivity,?_⟩
  intro q χ T Δ y₁ y₂ v hΔ hΔT hy₁ hy₂
  have hT0 : 0 < T := by linarith
  calc
    _ ≤ C*T^j*Real.exp (-|v|/2) := hb χ T Δ y₁ y₂ v hΔ hΔT hy₁ hy₂
    _ ≤ C*T^j*((2^A*(A.factorial : ℝ)*Real.exp (1/2))/(1+|v|)^A) :=
      mul_le_mul_of_nonneg_left (PlusCoshAmplitude.exp_abs_schwartz A v) (by positivity)
    _ = _ := by ring

lemma exists_amplitude_schwartz (A j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ v : ℝ), 1 ≤ Δ → Δ ≤ T → 0 < y₁ → 0 < y₂ →
      ‖iteratedDeriv j (amplitude χ T Δ y₁ y₂) v‖ ≤ C*T^j/(1+|v|)^A := by
  obtain ⟨C,hC,hb⟩ := exists_jet_schwartz A j 0 0
  refine ⟨C,hC,?_⟩
  intro q χ T Δ y₁ y₂ v hΔ hΔT hy₁ hy₂
  rw [iteratedDeriv_amplitude χ j hΔ hΔT hy₁ hy₂]
  exact hb χ T Δ y₁ y₂ v hΔ hΔT hy₁ hy₂

lemma integrableOn_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : IntegrableOn (amplitude χ T Δ y₁ y₂) (Ioi (0 : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound_nonneg 0 0 0
  apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 0).const_mul C).mono'
    (contDiff_amplitude χ hΔ hΔT hy₁ hy₂).continuous.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [amplitude_eq_jet χ hΔ hΔT hy₁ hy₂]
  simpa only [pow_zero,mul_one,show (-1/2 : ℝ)*v = -v/2 by ring] using hb χ T Δ y₁ y₂ v hΔ hΔT hy₁ hy₂ hv.le

end DirichletWeylBound.ShortCoshAmplitude
