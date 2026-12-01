module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLForwardSynthesis
public import Mathlib.MeasureTheory.Measure.OpenPos

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLPointwiseInversion
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open scoped ContDiff

/-- The exact spectral density is strictly positive on every positive open set. -/
instance spectral_isOpenPosMeasure : Measure.IsOpenPosMeasure spectral := by
  let : Measure.IsOpenPosMeasure base := Measure.IsOpenPosMeasure.comap volume
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  apply Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := base)
  exact withDensity_absolutelyContinuous' continuous_spectralWeight.measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall (fun t => (ENNReal.ofReal_pos.mpr (spectralWeight_pos t)).ne'))

/-- Actual forward synthesis agrees almost everywhere with the original smooth spectral packet. -/
theorem inversion_ae {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) :
    (fun t : Positive => KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h) t)
      =ᵐ[spectral] (fun t => h t) := by
  let g := PositiveComplexL2Tests.ofBounds h hh.continuous ha hs
  let G := KLHilbertCompactAPI.ofAmbient g
  have he := KLHilbertCompactAPI.embedding_compact g
  have hf := KLIntegrableForward.forward_ae
    (KLForwardSynthesis.continuous_positive ha h hh hc hs)
    (KLForwardSynthesis.integrable_majorant ha h hh hc hs)
    (embedding (toLp spectral G)) he
  rw [forward_embedding] at hf
  filter_upwards [hf, toLp_ae spectral G] with t ht hg
  have hr := KLIntegrableForward.raw_eq_integral (KLCompactIsometry.synthesis h) t
  exact hr.symm.trans (ht.symm.trans hg)

/-- Pointwise Kontorovich–Lebedev inversion for actual compact smooth positive spectral packets.
No density of the spatial synthesis range or spatial surjectivity is used. -/
theorem inversion {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) {t : ℝ} (ht : 0<t) :
    KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h) t = h t := by
  have H := Measure.eq_of_ae_eq (inversion_ae ha h hh hc hs)
    ((KLForwardSynthesis.continuous_forward ha h hh hc hs).comp continuous_subtype_val)
    (hh.continuous.comp continuous_subtype_val)
  exact congrFun H ⟨t,ht⟩

/-- The entire literal integral, with both conventional normalizations displayed. -/
theorem integral_inversion {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) {t : ℝ} (ht : 0<t) :
    (∫ x : ℝ in Ioi 0,
      ((2/Real.pi^2:ℂ) * ∫ s : ℝ in Ioi 0,
        h s * BesselK.K (I*s) x * (s*Real.sinh (Real.pi*s):ℝ)) *
      BesselK.K (I*t) x / (x:ℂ)) = h t := by
  exact inversion ha h hh hc hs ht

end DirichletWeylBound.KLPointwiseInversion
