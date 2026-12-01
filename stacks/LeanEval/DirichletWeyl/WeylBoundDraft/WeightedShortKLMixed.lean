module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLMixedDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLAFEWeightedShort

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortKLMixed
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open AFEWeightedShortPacket AFEWeightedShortSynthesis
open scoped ComplexConjugate
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} (χ : DirichletCharacter ℂ q)
  (j k : ℕ) (hj : 1≤j) (hk : 1≤k) (x y : ℝ) (hx : 0<x) (hy : 0<y)

include hΔ hT hj hk hx hy
lemma integrable_spectral : Integrable (fun t:Positive => packet T Δ χ j x t*conj (packet T Δ χ k y t)) spectral := by
  apply (L2.integrable_inner (vector T Δ hΔ hT χ k hk y hy) (vector T Δ hΔ hT χ j hj x hx)).congr
  filter_upwards [vector_ae T Δ hΔ hT χ j hj x hx,vector_ae T Δ hΔ hT χ k hk y hy] with t ht hu
  rw [ht,hu,RCLike.inner_apply]

lemma integrable_spatial : Integrable (fun u:Positive =>
    seed T Δ χ j x u*conj (seed T Δ χ k y u)) spatial := by
  apply (L2.integrable_inner (embedding (vector T Δ hΔ hT χ k hk y hy))
    (embedding (vector T Δ hΔ hT χ j hj x hx))).congr
  filter_upwards [embedding_ae T Δ hΔ hT χ j hj x hx,embedding_ae T Δ hΔ hT χ k hk y hy] with u hu hv
  rw [hu,hv,RCLike.inner_apply]

/-- Actual L2 KL synthesis preserves the mixed NEWshort pairing, without a spectral-Schwartz premise. -/
lemma pairing : (∫u:Positive,seed T Δ χ j x u*conj (seed T Δ χ k y u) ∂spatial)=
    ∫t:Positive,packet T Δ χ j x t*conj (packet T Δ χ k y t) ∂spectral := by
  calc
    _ = inner ℂ (embedding (vector T Δ hΔ hT χ k hk y hy))
        (embedding (vector T Δ hΔ hT χ j hj x hx)) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [embedding_ae T Δ hΔ hT χ j hj x hx,embedding_ae T Δ hΔ hT χ k hk y hy] with u hu hv
      rw [hu,hv,RCLike.inner_apply]
    _ = inner ℂ (vector T Δ hΔ hT χ k hk y hy) (vector T Δ hΔ hT χ j hj x hx) := embedding.inner_map_map _ _
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [vector_ae T Δ hΔ hT χ j hj x hx,vector_ae T Δ hΔ hT χ k hk y hy] with t ht hu
      rw [ht,hu,RCLike.inner_apply]

lemma integral_pairing :
    (∫u:ℝ in Ioi 0,seed T Δ χ j x u*conj (seed T Δ χ k y u)/(u:ℂ))=
      (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,packet T Δ χ j x t*conj (packet T Δ χ k y t)*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)) := by
  have H := pairing T Δ hΔ hT χ j k hj hk x y hx hy
  rw [KLHilbertMeasures.integral_spatial (fun u:ℝ => seed T Δ χ j x u*conj (seed T Δ χ k y u)),
    KLHilbertMeasures.integral_spectral (fun t:ℝ => packet T Δ χ j x t*conj (packet T Δ χ k y t))] at H
  calc
    _ = ∫u:ℝ in Ioi 0,spatialWeight u • (seed T Δ χ j x u*conj (seed T Δ χ k y u)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      simp only [spatialWeight,Complex.real_smul,ofReal_div,ofReal_one]
      ring
    _ = ∫t:ℝ in Ioi 0,spectralWeight t • (packet T Δ χ j x t*conj (packet T Δ χ k y t)) := H
    _ = _ := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [spectralWeight,Complex.real_smul,ofReal_mul,ofReal_div,ofReal_pow,ofReal_ofNat]
      ring

/-- The literal original 2pi-scaled NEWshort seeds have exactly the mixed 2/pi² KL diagonal. -/
lemma identity :
    (∫u:ℝ in Ioi 0,MixedSeedDiagonal.kernel
      (OriginalKLAFEWeightedShort.seed T Δ χ j x) (OriginalKLAFEWeightedShort.seed T Δ χ k y) u)=
      (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,packet T Δ χ j x t*conj (packet T Δ χ k y t)*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)) := by
  rw [OriginalKLAFEWeightedShort.seed,OriginalKLAFEWeightedShort.seed,OriginalKLMixedDiagonal.scaled_integral (by positivity)]
  exact integral_pairing T Δ hΔ hT χ j k hj hk x y hx hy

end DirichletWeylBound.WeightedShortKLMixed
