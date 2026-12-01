module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLDecaySynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSynthesis
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open AdmissibleShortRoot KLSpectralEnvelope

lemma memLp_cubic {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    MemLp (fun t : Positive => (1+|(t:ℝ)|)^3*‖root T Δ (t:ℝ)‖) 2 spectral := by
  have hc : Continuous (fun t : Positive => (1+|(t:ℝ)|)^3*‖root T Δ (t:ℝ)‖) :=
    (by fun_prop : Continuous (fun t : Positive => (1+|(t:ℝ)|)^3)).mul
      ((continuous_real T Δ).comp continuous_subtype_val).norm
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (AdmissibleShortL2.integrable_spectral_moment hΔ hT 6).congr
  filter_upwards [] with t
  rw [Real.norm_eq_abs,sq_abs,mul_pow,←pow_mul]

lemma integrable_envelope {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Integrable (fun t : Positive => ‖root T Δ (t:ℝ)‖*envelope t) spectral := by
  apply ((memLp_cubic hΔ hT).integrable_mul memLp_dual).congr
  filter_upwards [] with t
  change ((1+|(t:ℝ)|)^3*‖root T Δ (t:ℝ)‖)*dual t=‖root T Δ (t:ℝ)‖*envelope t
  unfold dual envelope
  have hp : 1+|(t:ℝ)|≠0 := by positivity
  field_simp

/-- The literal positive-axis inverse KL integral, with the exact normalization. -/
def seed (T Δ x : ℝ) : ℂ :=
  KLCompactIsometry.synthesis (fun t : ℝ => root T Δ (t:ℂ)) x

lemma seed_eq_raw (T Δ : ℝ) (x : Positive) : seed T Δ x=
    KLIntegrableSynthesis.raw (fun t : Positive => root T Δ (t:ℝ)) x :=
  (KLIntegrableSynthesis.raw_eq_synthesis (fun t : ℝ => root T Δ (t:ℂ)) x).symm

lemma integrable_kernel {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (x : Positive) :
    Integrable (fun t : Positive => root T Δ (t:ℝ)*BesselK.K (I*(t:ℝ)) x) spectral :=
  KLDecaySynthesis.integrable_kernel ((continuous_real T Δ).comp continuous_subtype_val)
    (integrable_envelope hΔ hT) x

lemma integrable_positive {T Δ x : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hx : 0<x) :
    IntegrableOn (fun t : ℝ => root T Δ (t:ℂ)*BesselK.K (I*t) x*
      (KLSpectralPacketLimit.weight t:ℂ)) (Ioi 0) := by
  have hi := (integrable_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le)
    (fun t : ℝ => root T Δ (t:ℂ)*BesselK.K (I*t) x)).mp (integrable_kernel hΔ hT ⟨x,hx⟩)
  apply IntegrableOn.congr_fun (hi.const_mul ((Real.pi:ℂ)^2/2)) _ measurableSet_Ioi
  intro t ht
  simp only [Complex.real_smul,spectralWeight,KLSpectralPacketLimit.weight,
    ofReal_mul,ofReal_div,ofReal_pow,ofReal_ofNat]
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

lemma continuous_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Continuous (fun x : Positive => seed T Δ x) := by
  simp_rw [seed_eq_raw]
  exact KLDecaySynthesis.continuous_raw ((continuous_real T Δ).comp continuous_subtype_val)
    (integrable_envelope hΔ hT)

lemma embedding_ae {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    (embedding (AdmissibleShortL2.vector T Δ hΔ hT) : Positive→ℂ)=ᵐ[spatial]
      (fun x => seed T Δ x) := by
  simp_rw [seed_eq_raw]
  exact KLDecaySynthesis.embedding_ae ((continuous_real T Δ).comp continuous_subtype_val)
    (integrable_envelope hΔ hT) _ (AdmissibleShortL2.vector_ae T Δ hΔ hT)

lemma memLp_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    MemLp (fun x : Positive => seed T Δ x) 2 spatial :=
  (memLp_congr_ae (embedding_ae hΔ hT)).mp
    (Lp.memLp (embedding (AdmissibleShortL2.vector T Δ hΔ hT)))

end DirichletWeylBound.AdmissibleShortSynthesis
