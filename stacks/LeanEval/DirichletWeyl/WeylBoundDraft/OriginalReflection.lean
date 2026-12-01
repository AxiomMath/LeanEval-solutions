module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionDomainMass
public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalReflection
open UpperHalfPlane HyperbolicQuotient EffectiveNebentypus ReflectionMatrix
open MeasureTheory CompactQuotientL2 CuspidalZeroMode ReflectionDomainMass
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The reflected original Hilbert class, obtained from its genuine reflected representative. -/
def value (F : DomainL2 q) : DomainL2 q := (memLp χ F).toLp (transformed χ F)

lemma value_ae (F : DomainL2 q) :
    value χ F =ᵐ[volume.restrict (gamma0Domain q)] transformed χ F := (memLp χ F).coeFn_toLp

lemma representative_value (F : DomainL2 q) :
    representative χ (value χ F) =ᵐ[volume] transformed χ F := by
  apply (EquivariantDomainL2.ae_domain_iff (character χ)
    (representative_automorphic χ _) (transformed_automorphic χ F)).mp
  exact (representative_ae_domain χ _).trans (value_ae χ F)

lemma value_add (F G : DomainL2 q) : value χ (F+G)=value χ F+value χ G := by
  have ht := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp (representative_add χ F G)
  apply Lp.ext
  filter_upwards [value_ae χ (F+G),value_ae χ F,value_ae χ G,
    ht.filter_mono (ae_mono Measure.restrict_le_self),Lp.coeFn_add (value χ F) (value χ G)] with z hfg hf hg ht ha
  simp only [Function.comp_def,Pi.add_apply] at ht ha
  rw [ha,hfg,hf,hg]
  exact ht

lemma value_smul (c : ℂ) (F : DomainL2 q) : value χ (c • F)=c • value χ F := by
  have ht := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp (representative_smul χ c F)
  apply Lp.ext
  filter_upwards [value_ae χ (c • F),value_ae χ F,
    ht.filter_mono (ae_mono Measure.restrict_le_self),Lp.coeFn_smul c (value χ F)] with z hcf hf ht ha
  simp only [Function.comp_def,Pi.smul_apply] at ht ha
  rw [ha,hcf,hf]
  exact ht

/-- The actual complex-linear isometry on the original full quotient Hilbert space. -/
def isometry : DomainL2 q →ₗᵢ[ℂ] DomainL2 q where
  toFun := value χ
  map_add' := value_add χ
  map_smul' := value_smul χ
  norm_map' := norm_toLp χ

/-- The actual bounded reflection operator. -/
def operator : DomainL2 q →L[ℂ] DomainL2 q := (isometry χ).toContinuousLinearMap

lemma norm_value (F : DomainL2 q) : ‖value χ F‖=‖F‖ := norm_toLp χ F

lemma involutive (F : DomainL2 q) : value χ (value χ F)=F := by
  have ht := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp (representative_value χ F)
  apply Lp.ext
  filter_upwards [value_ae χ (value χ F),ht.filter_mono (ae_mono Measure.restrict_le_self),
    representative_ae_domain χ F] with z hv ht hF
  simp only [Function.comp_def,transformed,J_involutive] at ht
  exact hv.trans (ht.trans hF)

/-- Surjectivity is proved by the same reflection, rather than postulated. -/
def equivalence : DomainL2 q ≃ₗᵢ[ℂ] DomainL2 q :=
  LinearIsometryEquiv.ofSurjective (isometry χ) (Function.Involutive.surjective (involutive χ))

lemma operator_involutive (F : DomainL2 q) : operator χ (operator χ F)=F := involutive χ F

lemma symmetric : LinearMap.IsSymmetric (operator χ).toLinearMap := by
  intro F G
  have h := (isometry χ).inner_map_map F (value χ G)
  change inner ℂ (value χ F) (value χ (value χ G))=inner ℂ F (value χ G) at h
  change inner ℂ (value χ F) G=inner ℂ F (value χ G)
  simpa only [involutive] using h

lemma selfAdjoint : IsSelfAdjoint (operator χ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (symmetric χ)

/-- The canonical reflected class is globally the actual geometric reflection almost everywhere. -/
lemma operator_representative (F : DomainL2 q) :
    representative χ (operator χ F) =ᵐ[volume] (fun z => representative χ F (J • z)) := representative_value χ F

end DirichletWeylBound.OriginalReflection
