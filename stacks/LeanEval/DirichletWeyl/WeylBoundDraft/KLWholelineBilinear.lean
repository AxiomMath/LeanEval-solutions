module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLWholelineInversion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLWholelineBilinear
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open scoped SchwartzMap ComplexConjugate
variable (h g : ℝ→ℂ) (hh : Continuous h) (hg : Continuous g) (W V : 𝓢(ℝ,ℂ))
    (hW : ∀t,W t=h t*(KLSpectralPacketLimit.weight t:ℂ))
    (hV : ∀t,V t=g t*(KLSpectralPacketLimit.weight t:ℂ))

include hh hg hW hV

lemma integrable_spectral : Integrable (fun t:Positive => h t*conj (g t)) spectral := by
  apply (L2.integrable_inner (KLWholelineLp.vector g hg V hV) (KLWholelineLp.vector h hh W hW)).congr
  filter_upwards [KLWholelineLp.vector_ae h hh W hW,KLWholelineLp.vector_ae g hg V hV] with t ht hu
  rw [ht,hu,RCLike.inner_apply]

lemma integrable_spatial : Integrable (fun x:Positive =>
    KLCompactIsometry.synthesis h x*conj (KLCompactIsometry.synthesis g x)) spatial := by
  apply (L2.integrable_inner (embedding (KLWholelineLp.vector g hg V hV))
    (embedding (KLWholelineLp.vector h hh W hW))).congr
  filter_upwards [KLWholelineInversion.embedding_ae h hh W hW,
    KLWholelineInversion.embedding_ae g hg V hV] with x hx hy
  rw [hx,hy,RCLike.inner_apply]

/-- The actual noncompact inverse KL transform preserves the complex mixed pairing. -/
lemma pairing : (∫x:Positive,KLCompactIsometry.synthesis h x*conj (KLCompactIsometry.synthesis g x) ∂spatial)=
    ∫t:Positive,h t*conj (g t) ∂spectral := by
  calc
    _ = inner ℂ (embedding (KLWholelineLp.vector g hg V hV))
        (embedding (KLWholelineLp.vector h hh W hW)) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [KLWholelineInversion.embedding_ae h hh W hW,
        KLWholelineInversion.embedding_ae g hg V hV] with x hx hy
      rw [hx,hy,RCLike.inner_apply]
    _ = inner ℂ (KLWholelineLp.vector g hg V hV) (KLWholelineLp.vector h hh W hW) := embedding.inner_map_map _ _
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [KLWholelineLp.vector_ae h hh W hW,KLWholelineLp.vector_ae g hg V hV] with t ht hu
      rw [ht,hu,RCLike.inner_apply]

/-- Conventional dx/x pairing and exact (2/pi²)t*sinh(pi*t) spectral measure. -/
lemma integral_pairing :
    (∫x:ℝ in Ioi 0,KLCompactIsometry.synthesis h x*conj (KLCompactIsometry.synthesis g x)/(x:ℂ))=
      (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,h t*conj (g t)*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)) := by
  have H := pairing h g hh hg W V hW hV
  rw [KLHilbertMeasures.integral_spatial (fun x:ℝ => KLCompactIsometry.synthesis h x*conj (KLCompactIsometry.synthesis g x)),
    KLHilbertMeasures.integral_spectral (fun t:ℝ => h t*conj (g t))] at H
  calc
    _ = ∫x:ℝ in Ioi 0,spatialWeight x • (KLCompactIsometry.synthesis h x*conj (KLCompactIsometry.synthesis g x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [spatialWeight,Complex.real_smul,ofReal_div,ofReal_one]
      ring
    _ = ∫t:ℝ in Ioi 0,spectralWeight t • (h t*conj (g t)) := H
    _ = _ := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [spectralWeight,Complex.real_smul,ofReal_mul,ofReal_div,ofReal_pow,ofReal_ofNat]
      ring

end DirichletWeylBound.KLWholelineBilinear
