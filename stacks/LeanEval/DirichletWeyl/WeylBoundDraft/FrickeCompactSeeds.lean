module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFricke
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionCompactSeeds
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothSeedLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeCompactSeeds
open UpperHalfPlane HyperbolicQuotient EffectiveNebentypus FrickeMatrix FrickeGamma0
open WeightedGradientL2 WeightedCompactPoincare CompactPoincareSeries
open MeasureTheory CompactQuotientL2 CuspidalZeroMode CompactEuclideanGreen

/-- The actual compact smooth pullback by the genuine positive-determinant Fricke matrix. -/
def seed (q : ℕ) [NeZero q] (φ : SmoothSeed) : SmoothSeed :=
  TransportedSmoothSeed.seed (W q) (det_pos q) φ

lemma seed_coe (q : ℕ) [NeZero q] (φ : SmoothSeed) (z : ℍ) :
    (seed q φ).val z=φ.val (W q • z : ℍ) := TransportedSmoothSeed.seed_coe _ _ _ _

lemma seed_involutive (q : ℕ) [NeZero q] (φ : SmoothSeed) : seed q (seed q φ)=φ := by
  apply Subtype.ext
  funext z
  by_cases hz : 0<z.im
  · change (seed q (seed q φ)).val (⟨z,hz⟩:ℍ)=φ.val (⟨z,hz⟩:ℍ)
    rw [seed_coe,seed_coe,FrickeMatrix.involutive]
  · have hφ : φ.val z=0 := image_eq_zero_of_notMem_tsupport (fun h => hz (φ.property.1.2 h))
    change TransportedSmoothSeed.pull (W q) (seed q φ) z=φ.val z
    rw [TransportedSmoothSeed.pull,Set.indicator_of_notMem (show z ∉ upper from hz),hφ]

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma series (φ : SmoothSeed) (z : ℍ) :
    wseries (character (χ⁻¹)) (seed q φ).val z = wseries (character χ) φ.val (W q • z) := by
  have he (g : effectiveGamma0 q) :
      wterm (character (χ⁻¹)) (seed q φ).val g z =
        wterm (character χ) φ.val (effective g) (W q • z) := by
    simp only [wterm,term,seed_coe,←effective_smul,character_effective]
  simp only [wseries,he]
  exact (FrickeGamma0.equiv (q := q)).tsum_eq (fun g => wterm (character χ) φ.val g (W q • z))

lemma operator_value (φ : SmoothSeed) :
    OriginalFricke.operator χ (WeightedGradientL2.value (character χ) (norm_character χ) φ)=
      WeightedGradientL2.value (character (χ⁻¹)) (norm_character (χ⁻¹)) (seed q φ) := by
  have hh := (measurePreserving_smul (W q) volume).quasiMeasurePreserving.ae_eq_comp
    (ReflectionCompactSeeds.representative_seed χ φ)
  apply Lp.ext
  filter_upwards [OriginalFricke.value_ae χ (WeightedGradientL2.value (character χ) (norm_character χ) φ),
    hh.filter_mono (ae_mono Measure.restrict_le_self),
    (wseries_memLp (character (χ⁻¹)) (norm_character (χ⁻¹)) (seed q φ).property.1
      (seed q φ).property.2.continuous).coeFn_toLp] with z hv hh hs
  change (OriginalFricke.value χ (WeightedGradientL2.value (character χ) (norm_character χ) φ)) z=_
  change (WeightedGradientL2.value (character (χ⁻¹)) (norm_character (χ⁻¹)) (seed q φ) : DomainL2 q) z =
    wseries (character (χ⁻¹)) (seed q φ).val z at hs
  rw [hv,hs]
  exact hh.trans (series χ φ z).symm

omit χ in
lemma seed_lap (φ : SmoothSeed) :
    seed q (SmoothSeedLaplacian.lap φ) = SmoothSeedLaplacian.lap (seed q φ) :=
  (SmoothSeedLaplacian.lap_transport (W q) (det_pos q) φ).symm

lemma operator_lapValue (φ : SmoothSeed) :
    OriginalFricke.operator χ (lapValue (character χ) (norm_character χ) φ)=
      lapValue (character (χ⁻¹)) (norm_character (χ⁻¹)) (seed q φ) := by
  change OriginalFricke.operator χ
      (WeightedGradientL2.value (character χ) (norm_character χ) (SmoothSeedLaplacian.lap φ))=
    WeightedGradientL2.value (character (χ⁻¹)) (norm_character (χ⁻¹))
      (SmoothSeedLaplacian.lap (seed q φ))
  rw [operator_value,seed_lap]

end DirichletWeylBound.FrickeCompactSeeds
