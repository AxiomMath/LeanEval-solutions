module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalClosedH1
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocalH1Identification
open MeasureTheory Complex CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open HyperbolicQuotient CompactQuotientL2 CuspidalZeroMode WeightedGradientL2
open LocalCutoffCalculus LocalCutoffSeed LocalClosedH1 EffectiveNebentypus AutomorphicClosedForm
open RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean
open scoped ENNReal Topology
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The extended H1 value is exactly the bounded canonical-representative cutoff on the original L2 inclusion. -/
theorem localValue_eq (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ)
    (u : FormDomain (character χ) (norm_character χ)) :
    localValue (character χ) (norm_character χ) c ℓ u =
      LocalCutoffL2.map χ c ℓ (inclusion (character χ) (norm_character χ) u) := by
  refine (originalGraph_dense (character χ) (norm_character χ)).induction_on
    (p := fun v => localValue (character χ) (norm_character χ) c ℓ v =
      LocalCutoffL2.map χ c ℓ (inclusion (character χ) (norm_character χ) v)) u ?_ ?_
  · exact isClosed_eq (localValue (character χ) (norm_character χ) c ℓ).continuous
      ((LocalCutoffL2.map χ c ℓ).continuous.comp (inclusion (character χ) (norm_character χ)).continuous)
  · intro φ
    change h1ToL2 (μ := (volume : Measure ℂ))
      (localization (character χ) (norm_character χ) c ℓ (originalGraph (character χ) (norm_character χ) φ)) = _
    rw [localization_test, h1ToL2_coreToH1, originalGraph_value, LocalCutoffL2.map_test]

/-- Almost-everywhere identification with the actual representative, valid on the whole plane. -/
theorem localValue_ae (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ)
    (u : FormDomain (character χ) (norm_character χ)) :
    localValue (character χ) (norm_character χ) c ℓ u =ᵐ[volume]
      fun z : ℂ => c.η z * ℓ (representative χ (inclusion (character χ) (norm_character χ) u)
        (UpperHalfPlane.ofComplex z)) := by
  rw [localValue_eq]
  exact LocalCutoffL2.map_ae χ c ℓ _

/-- On an actual compact core where the cutoff is one, the compact map is the actual component restriction. -/
theorem localValue_ae_on (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) {K : Set UpperHalfPlane}
    (hK : MeasurableSet K) (hc : ∀ z ∈ K, c.η z = 1)
    (u : FormDomain (character χ) (norm_character χ)) :
    localValue (character χ) (norm_character χ) c ℓ u =ᵐ[volume.restrict (UpperHalfPlane.coe '' K)]
      fun z : ℂ => ℓ (representative χ (inclusion (character χ) (norm_character χ) u)
        (UpperHalfPlane.ofComplex z)) := by
  filter_upwards [(localValue_ae χ c ℓ u).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hK)] with z hz hmem
  rcases hmem with ⟨w,hw,rfl⟩
  rw [hz,hc w hw,one_mul]

/-- Uniform boundedness of the genuine localized value and gradient in the original graph norm. -/
theorem exists_norm_bound (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) : ∃ C : ℝ, ∀ u : FormDomain (character χ) (norm_character χ),
    ‖localization (character χ) (norm_character χ) c ℓ u‖ ≤ C * ‖u‖ :=
  ⟨‖localization (character χ) (norm_character χ) c ℓ‖,
    (localization (character χ) (norm_character χ) c ℓ).le_opNorm⟩

end DirichletWeylBound.LocalH1Identification
