module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedTestForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionCompactSeeds
open UpperHalfPlane HyperbolicQuotient EffectiveNebentypus ReflectionMatrix ReflectionGamma0
open ReflectionDifferential WeightedGradientL2 WeightedCompactPoincare CompactPoincareSeries
open MeasureTheory CompactQuotientL2 CuspidalZeroMode CompactEuclideanGreen
open scoped ContDiff
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- Reflection on the actual compact smooth seed space. -/
def seed (φ : SmoothSeed) : SmoothSeed :=
  ⟨φ.val ∘ plane, support φ.property.1, smooth φ.property.2⟩

@[simp] lemma seed_apply (φ : SmoothSeed) (z : ℂ) : (seed φ).val z=φ.val (plane z) := rfl

lemma plane_coe (z : UpperHalfPlane) : plane z=(J • z : UpperHalfPlane) := (coe_J_smul z).symm

/-- Genuine full-group reindexing of the compact Poincare series, not a chosen equivariant model. -/
lemma series (φ : ℂ → ℂ) (z : UpperHalfPlane) :
    wseries (character χ) (φ ∘ plane) z=wseries (character χ) φ (J • z) := by
  have he (g : effectiveGamma0 q) :
      wterm (character χ) (φ ∘ plane) g z=wterm (character χ) φ (effective g) (J • z) := by
    simp only [wterm,term,Function.comp_apply,plane_coe,← effective_smul,character_effective]
  simp only [wseries,he]
  exact (ReflectionGamma0.equiv q).tsum_eq (fun g => wterm (character χ) φ g (J • z))

lemma representative_seed (φ : SmoothSeed) :
    representative χ (WeightedGradientL2.value (character χ) (norm_character χ) φ) =ᵐ[volume]
      wseries (character χ) φ.val := by
  apply (EquivariantDomainL2.ae_domain_iff (character χ)
    (representative_automorphic χ _) (wseries_smul (character χ) φ.val)).mp
  exact (representative_ae_domain χ _).trans
    (wseries_memLp (character χ) (norm_character χ) φ.property.1 φ.property.2.continuous).coeFn_toLp

/-- The actual bounded reflection sends an original test class to its explicit reflected seed. -/
lemma operator_value (φ : SmoothSeed) :
    OriginalReflection.operator χ (WeightedGradientL2.value (character χ) (norm_character χ) φ)=
      WeightedGradientL2.value (character χ) (norm_character χ) (seed φ) := by
  have hh := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp (representative_seed χ φ)
  apply Lp.ext
  filter_upwards [OriginalReflection.value_ae χ (WeightedGradientL2.value (character χ) (norm_character χ) φ),
    hh.filter_mono (ae_mono Measure.restrict_le_self),
    (wseries_memLp (character χ) (norm_character χ) (seed φ).property.1
      (seed φ).property.2.continuous).coeFn_toLp] with z hv hh hs
  change (OriginalReflection.value χ (WeightedGradientL2.value (character χ) (norm_character χ) φ)) z=_
  change (WeightedGradientL2.value (character χ) (norm_character χ) (seed φ) : DomainL2 q) z =
    wseries (character χ) (seed φ).val z at hs
  rw [hv,hs]
  exact hh.trans (series χ φ.val z).symm

/-- Genuine compact hyperbolic Laplacian seed. -/
def lapSeed (φ : SmoothSeed) : SmoothSeed :=
  ⟨hypLap φ.val,CompactPoincareLaplacian.support_hypLap φ.property.1,
    CompactPoincareLaplacian.smooth_hypLap φ.property.2⟩

lemma seed_lapSeed (φ : SmoothSeed) : seed (lapSeed φ)=lapSeed (seed φ) := by
  apply Subtype.ext
  exact (hypLap_comp φ.property.2).symm

/-- The reflected compact test has the reflected actual differential Laplacian class. -/
lemma operator_lapValue (φ : SmoothSeed) :
    OriginalReflection.operator χ (lapValue (character χ) (norm_character χ) φ)=
      lapValue (character χ) (norm_character χ) (seed φ) := by
  change OriginalReflection.operator χ (WeightedGradientL2.value (character χ) (norm_character χ) (lapSeed φ))=
    WeightedGradientL2.value (character χ) (norm_character χ) (lapSeed (seed φ))
  rw [operator_value,seed_lapSeed]

end DirichletWeylBound.ReflectionCompactSeeds
