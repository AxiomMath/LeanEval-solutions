module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortPacket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortSynthesis
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open AFEWeightedShortPacket KLSpectralEnvelope

variable {q : ℕ} (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x)

include hΔ hT hj hx in
lemma integrable_envelope :
    Integrable (fun t : Positive => ‖packet T Δ χ j x t‖*envelope t) spectral := by
  apply ((memLp_polynomial hΔ hT χ j hj hx 3).integrable_mul memLp_dual).congr
  filter_upwards [] with t
  change ((1+|(t:ℝ)|)^3*‖packet T Δ χ j x t‖)*dual t=‖packet T Δ χ j x t‖*envelope t
  unfold dual envelope
  have hp : 1+|(t:ℝ)|≠0 := by positivity
  field_simp

/-- The literal positive-axis inverse KL integral of the actual weighted packet. -/
def seed (u : ℝ) : ℂ := KLCompactIsometry.synthesis (packet T Δ χ j x) u

lemma seed_eq_raw (u : Positive) : seed T Δ χ j x u=
    KLIntegrableSynthesis.raw (fun t : Positive => packet T Δ χ j x t) u :=
  (KLIntegrableSynthesis.raw_eq_synthesis (packet T Δ χ j x) u).symm

include hΔ hT hj hx in
lemma integrable_kernel (u : Positive) :
    Integrable (fun t : Positive => packet T Δ χ j x t*BesselK.K (I*(t:ℝ)) u) spectral :=
  KLDecaySynthesis.integrable_kernel ((AFEWeightedShortPacket.continuous T Δ χ j hj hx).comp continuous_subtype_val)
    (integrable_envelope T Δ hΔ hT χ j hj x hx) u

include hΔ hT hj hx in
lemma continuous_seed : Continuous (fun u : Positive => seed T Δ χ j x u) := by
  simp_rw [seed_eq_raw]
  exact KLDecaySynthesis.continuous_raw ((AFEWeightedShortPacket.continuous T Δ χ j hj hx).comp continuous_subtype_val)
    (integrable_envelope T Δ hΔ hT χ j hj x hx)

include hΔ hT hj hx in
lemma embedding_ae :
    (embedding (vector T Δ hΔ hT χ j hj x hx) : Positive→ℂ)=ᵐ[spatial]
      (fun u => seed T Δ χ j x u) := by
  simp_rw [seed_eq_raw]
  exact KLDecaySynthesis.embedding_ae ((AFEWeightedShortPacket.continuous T Δ χ j hj hx).comp continuous_subtype_val)
    (integrable_envelope T Δ hΔ hT χ j hj x hx) _ (vector_ae T Δ hΔ hT χ j hj x hx)

include hΔ hT hj hx in
lemma memLp_seed : MemLp (fun u : Positive => seed T Δ χ j x u) 2 spatial :=
  (memLp_congr_ae (embedding_ae T Δ hΔ hT χ j hj x hx)).mp
    (Lp.memLp (embedding (vector T Δ hΔ hT χ j hj x hx)))

include hΔ hT hj hx in
lemma norm_identity :
    (∫u : Positive,‖seed T Δ χ j x u‖^2 ∂spatial)=
      ∫t : Positive,‖packet T Δ χ j x t‖^2 ∂spectral := by
  calc
    _ = ∫u : Positive,‖embedding (vector T Δ hΔ hT χ j hj x hx) u‖^2 ∂spatial := by
      apply integral_congr_ae
      filter_upwards [embedding_ae T Δ hΔ hT χ j hj x hx] with u hu
      rw [hu]
    _ = ‖embedding (vector T Δ hΔ hT χ j hj x hx)‖^2 := (KLCompactLinear.norm_sq_integral _).symm
    _ = ‖vector T Δ hΔ hT χ j hj x hx‖^2 := by rw [embedding.norm_map]
    _ = ∫t : Positive,‖vector T Δ hΔ hT χ j hj x hx t‖^2 ∂spectral := KLCompactLinear.norm_sq_integral _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [vector_ae T Δ hΔ hT χ j hj x hx] with t ht
      rw [ht]

include hΔ hT hj hx in
lemma isometry :
    IntegrableOn (fun u : ℝ => ‖seed T Δ χ j x u‖^2/u) (Ioi 0) ∧
      (∫u : ℝ in Ioi 0,‖seed T Δ χ j x u‖^2/u)=
        (2/Real.pi^2)*(∫t : ℝ in Ioi 0,‖packet T Δ χ j x t‖^2*t*Real.sinh (Real.pi*t)) := by
  have hm:=memLp_seed T Δ hΔ hT χ j hj x hx
  have hi:=(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  rw [integrable_spatial (fun u : ℝ => ‖seed T Δ χ j x u‖^2)] at hi
  have he:=norm_identity T Δ hΔ hT χ j hj x hx
  rw [integral_spatial (fun u : ℝ => ‖seed T Δ χ j x u‖^2),
    integral_spectral (fun t : ℝ => ‖packet T Δ χ j x t‖^2)] at he
  have hs : (∫t : ℝ in Ioi 0,spectralWeight t • ‖packet T Δ χ j x t‖^2)=
      (2/Real.pi^2)*(∫t : ℝ in Ioi 0,‖packet T Δ χ j x t‖^2*t*Real.sinh (Real.pi*t)) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [spectralWeight,smul_eq_mul]
    ring
  rw [hs] at he
  exact ⟨by simpa only [spatialWeight,smul_eq_mul,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using hi,
    by simpa only [spatialWeight,smul_eq_mul,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using he⟩

end DirichletWeylBound.AFEWeightedShortSynthesis
