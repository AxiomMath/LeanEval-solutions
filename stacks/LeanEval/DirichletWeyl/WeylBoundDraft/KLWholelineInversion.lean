module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLWholelineFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLWholelineLp
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLIntegrableSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLLogSchwartzForward
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLPointwiseInversion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLWholelineInversion
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open scoped SchwartzMap

/-- Actual noncompact synthesis represents the previously constructed Hilbert isometry. -/
theorem embedding_ae (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    (embedding (KLWholelineLp.vector h hh W hW) : Positive → ℂ) =ᵐ[spatial]
      (fun x => KLCompactIsometry.synthesis h x) := by
  have H := KLIntegrableSynthesis.embedding_ae (hh.comp continuous_subtype_val)
    (KLWholelineLp.integrable h W hW) (KLWholelineLp.vector h hh W hW) (KLWholelineLp.vector_ae h hh W hW)
  filter_upwards [H] with x hx
  exact hx.trans (KLIntegrableSynthesis.raw_eq_synthesis h x)

theorem memLp_synthesis (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    MemLp (fun x : Positive => KLCompactIsometry.synthesis h x) 2 spatial :=
  (Lp.memLp (embedding (KLWholelineLp.vector h hh W hW))).ae_eq (embedding_ae h hh W hW)

lemma norm_identity (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    (∫x:Positive,‖KLCompactIsometry.synthesis h x‖^2 ∂spatial) = ∫t:Positive,‖h t‖^2 ∂spectral := by
  calc
    _ = ∫x:Positive,‖embedding (KLWholelineLp.vector h hh W hW) x‖^2 ∂spatial := by
      apply integral_congr_ae
      filter_upwards [embedding_ae h hh W hW] with x hx
      rw [hx]
    _ = ‖embedding (KLWholelineLp.vector h hh W hW)‖^2 := (KLCompactLinear.norm_sq_integral _).symm
    _ = ‖KLWholelineLp.vector h hh W hW‖^2 := by rw [embedding.norm_map]
    _ = ∫t:Positive,‖KLWholelineLp.vector h hh W hW t‖^2 ∂spectral := KLCompactLinear.norm_sq_integral _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [KLWholelineLp.vector_ae h hh W hW] with t ht
      rw [ht]

/-- The true noncompact positive-axis synthesis has the exact conventional norm identity. -/
theorem isometry (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    IntegrableOn (fun x : ℝ => ‖KLCompactIsometry.synthesis h x‖^2/x) (Ioi 0) ∧
    (∫x:ℝ in Ioi 0,‖KLCompactIsometry.synthesis h x‖^2/x) =
      (2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖h t‖^2*t*Real.sinh (Real.pi*t)) := by
  have hm := memLp_synthesis h hh W hW
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  rw [integrable_spatial (fun x : ℝ => ‖KLCompactIsometry.synthesis h x‖^2)] at hi
  have he := norm_identity h hh W hW
  rw [integral_spatial (fun x : ℝ => ‖KLCompactIsometry.synthesis h x‖^2),
    integral_spectral (fun t : ℝ => ‖h t‖^2)] at he
  have hs : (∫t:ℝ in Ioi 0,spectralWeight t • ‖h t‖^2) =
      (2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖h t‖^2*t*Real.sinh (Real.pi*t)) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [spectralWeight,smul_eq_mul]
    ring
  rw [hs] at he
  exact ⟨by simpa only [spatialWeight,smul_eq_mul,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using hi,
    by simpa only [spatialWeight,smul_eq_mul,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using he⟩

lemma continuous_positive (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    Continuous (fun x : Positive => KLCompactIsometry.synthesis h x) := by
  have H := KLIntegrableSynthesis.continuous_raw (hh.comp continuous_subtype_val) (KLWholelineLp.integrable h W hW)
  convert H using 1
  funext x
  exact (KLIntegrableSynthesis.raw_eq_synthesis h x).symm

lemma integrable_majorant (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    Integrable (fun x : Positive => ‖KLCompactIsometry.synthesis h x‖*‖BesselK.K 0 x‖) spatial := by
  apply (KLLogSchwartzForward.integrable_majorant (KLWholelineFourier.profile h W hW)).congr
  apply Filter.Eventually.of_forall
  intro x
  simp only [KLLogSchwartzForward.value, KLWholelineFourier.profile_log h he W hW x.property]

lemma forward_eq_profile (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h) =
      KLHilbertCompactAPI.forwardIntegral (KLLogSchwartzForward.value (KLWholelineFourier.profile h W hW)) := by
  funext t
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [KLLogSchwartzForward.value, KLWholelineFourier.profile_log h he W hW hx]

/-- Absolute convergence holds at every real order, including zero. -/
theorem integrable_forward (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) (t : ℝ) :
    IntegrableOn (fun x : ℝ => KLCompactIsometry.synthesis h x*BesselK.K (I*t) x/(x:ℂ)) (Ioi 0) := by
  apply (KLLogSchwartzForward.integrable_forward (KLWholelineFourier.profile h W hW) t).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [KLLogSchwartzForward.value,KLWholelineFourier.profile_log h he W hW hx]

theorem continuous_forward (h : ℝ → ℂ) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    Continuous (KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h)) := by
  rw [forward_eq_profile h he W hW]
  exact KLLogSchwartzForward.continuous_forward _

lemma inversion_ae (h : ℝ → ℂ) (hh : Continuous h) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) :
    (fun t : Positive => KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h) t) =ᵐ[spectral]
      (fun t => h t) := by
  have H := KLIntegrableForward.forward_ae (continuous_positive h hh W hW) (integrable_majorant h he W hW)
    (embedding (KLWholelineLp.vector h hh W hW)) (embedding_ae h hh W hW)
  rw [forward_embedding] at H
  filter_upwards [H,KLWholelineLp.vector_ae h hh W hW] with t ht hv
  exact (KLIntegrableForward.raw_eq_integral (KLCompactIsometry.synthesis h) t).symm.trans (ht.symm.trans hv)

theorem inversion_pos (h : ℝ → ℂ) (hh : Continuous h) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) {t : ℝ} (ht : 0<t) :
    KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h) t=h t := by
  have H := Measure.eq_of_ae_eq (inversion_ae h hh he W hW)
    ((continuous_forward h he W hW).comp continuous_subtype_val) (hh.comp continuous_subtype_val)
  exact congrFun H ⟨t,ht⟩

theorem inversion_nonneg (h : ℝ → ℂ) (hh : Continuous h) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) {t : ℝ} (ht : 0≤t) :
    KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h) t=h t := by
  have H : EqOn (KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h)) h (Ioi 0) :=
    fun t ht => inversion_pos h hh he W hW ht
  exact H.closure (continuous_forward h he W hW) hh (by simpa only [closure_Ioi,mem_Ici] using ht)

lemma forward_even (f : ℝ → ℂ) : Function.Even (KLHilbertCompactAPI.forwardIntegral f) := by
  intro t
  simp only [KLHilbertCompactAPI.forwardIntegral,Complex.ofReal_neg,mul_neg,BesselK.K_neg_order]

/-- Genuine all-real inversion; h(0) is unrestricted and recovered by continuity. -/
theorem inversion_abs (h : ℝ → ℂ) (hh : Continuous h) (he : Function.Even h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*(KLSpectralPacketLimit.weight t:ℂ)) (t : ℝ) :
    KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h) t=h |t| := by
  by_cases ht : 0≤t
  · rw [abs_of_nonneg ht]
    exact inversion_nonneg h hh he W hW ht
  · rw [abs_of_neg (lt_of_not_ge ht), ←forward_even (KLCompactIsometry.synthesis h) t]
    exact inversion_nonneg h hh he W hW (by linarith)

end DirichletWeylBound.KLWholelineInversion
