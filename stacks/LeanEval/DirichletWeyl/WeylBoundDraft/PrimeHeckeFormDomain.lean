module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeCoreLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoreEnergyBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoreGraphExtension
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFormIntertwining

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeFormDomain
open WeightedGradientL2 WeightedTestForm CompactQuotientL2 EffectiveNebentypus
open AutomorphicDirichletForm AutomorphicClosedForm
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hpq : p.Coprime q)

/-- Genuine compact-core gradient estimate for the actual symmetric Hecke twist. -/
lemma gradient_bound (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) :
    ‖gradient (character χ) (norm_character χ) (PrimeHeckeCoreLaplacian.seed p χ φ)‖ ≤
      ‖OriginalPrimeHecke.twisted p hpq χ‖ * ‖gradient (character χ) (norm_character χ) φ‖ :=
  CoreEnergyBound.gradient_le (value (character χ) (norm_character χ))
    (lapValue (character χ) (norm_character χ)) (gradient (character χ) (norm_character χ))
    (PrimeHeckeCoreLaplacian.seed p χ) (OriginalPrimeHecke.twisted p hpq χ)
    (PrimeHeckeSymmetry.operator_symmetric p hpq χ)
    (fun x => (PrimeHeckeCoreLaplacian.operator_value p hpq χ x).symm)
    (fun x => (PrimeHeckeCoreLaplacian.operator_lapValue p hpq χ x).symm)
    (green_inner (character χ) (norm_character χ)) φ

/-- The actual twist acts on the original compact Poincare test domain. -/
def testMap (χ : DirichletCharacter ℂ q) :
    testDomain (character χ) (norm_character χ) →ₗ[ℂ] testDomain (character χ) (norm_character χ) where
  toFun f := ⟨OriginalPrimeHecke.twisted p hpq χ f.val, by
    refine ⟨PrimeHeckeCoreLaplacian.seed p χ (representative (character χ) (norm_character χ) f), ?_⟩
    change value (character χ) (norm_character χ) _ = _
    rw [← PrimeHeckeCoreLaplacian.operator_value, value_representative]⟩
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' c f := Subtype.ext (map_smul _ _ _)

lemma testMap_value (χ : DirichletCharacter ℂ q) (f : testDomain (character χ) (norm_character χ)) :
    (testMap p hpq χ f).val = OriginalPrimeHecke.twisted p hpq χ f.val := rfl

lemma testMap_ofSeed (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) :
    testMap p hpq χ (ofSeed (character χ) (norm_character χ) φ) =
      ofSeed (character χ) (norm_character χ) (PrimeHeckeCoreLaplacian.seed p χ φ) :=
  Subtype.ext (PrimeHeckeCoreLaplacian.operator_value p hpq χ φ)

lemma domainGradient_bound (χ : DirichletCharacter ℂ q)
    (f : testDomain (character χ) (norm_character χ)) :
    ‖domainGradient (character χ) (norm_character χ) (testMap p hpq χ f)‖ ≤
      ‖OriginalPrimeHecke.twisted p hpq χ‖ * ‖domainGradient (character χ) (norm_character χ) f‖ := by
  let φ := representative (character χ) (norm_character χ) f
  have hf : ofSeed (character χ) (norm_character χ) φ = f :=
    Subtype.ext (value_representative (character χ) (norm_character χ) f)
  rw [← hf, testMap_ofSeed, domainGradient_ofSeed, domainGradient_ofSeed]
  exact gradient_bound p hpq χ φ

lemma graph_bound (χ : DirichletCharacter ℂ q)
    (f : testDomain (character χ) (norm_character χ)) :
    ‖testInclusion (character χ) (norm_character χ) (testMap p hpq χ f)‖ ≤
      ‖OriginalPrimeHecke.twisted p hpq χ‖ * ‖testInclusion (character χ) (norm_character χ) f‖ :=
  CoreGraphExtension.core_bound _ _ (testMap p hpq χ) (OriginalPrimeHecke.twisted p hpq χ)
    (testMap_value p hpq χ) _ (norm_nonneg _) le_rfl (domainGradient_bound p hpq χ) f

/-- Bounded extension on the original closed form domain, produced by actual graph closure. -/
def twistedFormMap (χ : DirichletCharacter ℂ q) :
    FormDomain (character χ) (norm_character χ) →L[ℂ] FormDomain (character χ) (norm_character χ) :=
  CoreGraphExtension.extension _ (domainGradient (character χ) (norm_character χ)) (testMap p hpq χ)

lemma twistedFormMap_test (χ : DirichletCharacter ℂ q)
    (f : testDomain (character χ) (norm_character χ)) :
    twistedFormMap p hpq χ (testInclusion (character χ) (norm_character χ) f) =
      testInclusion (character χ) (norm_character χ) (testMap p hpq χ f) :=
  CoreGraphExtension.extension_core _ _ _ _ (graph_bound p hpq χ) f

lemma inclusion_twistedFormMap (χ : DirichletCharacter ℂ q)
    (f : FormDomain (character χ) (norm_character χ)) :
    inclusion (character χ) (norm_character χ) (twistedFormMap p hpq χ f) =
      OriginalPrimeHecke.twisted p hpq χ (inclusion (character χ) (norm_character χ) f) :=
  CoreGraphExtension.value_extension _ _ _ _ (testMap_value p hpq χ) _ (graph_bound p hpq χ) f

lemma norm_twistedFormMap_le (χ : DirichletCharacter ℂ q) :
    ‖twistedFormMap p hpq χ‖ ≤ ‖OriginalPrimeHecke.twisted p hpq χ‖ :=
  CoreGraphExtension.norm_extension_le _ _ _ _ (norm_nonneg _) (graph_bound p hpq χ)

lemma test_energy (χ : DirichletCharacter ℂ q)
    (f g : testDomain (character χ) (norm_character χ)) :
    form (character χ) (norm_character χ) (testMap p hpq χ f) g =
      form (character χ) (norm_character χ) f (testMap p hpq χ g) := by
  let φ := representative (character χ) (norm_character χ) f
  let ψ := representative (character χ) (norm_character χ) g
  have hf : ofSeed (character χ) (norm_character χ) φ = f :=
    Subtype.ext (value_representative (character χ) (norm_character χ) f)
  have hg : ofSeed (character χ) (norm_character χ) ψ = g :=
    Subtype.ext (value_representative (character χ) (norm_character χ) g)
  rw [← hf, ← hg, testMap_ofSeed, testMap_ofSeed, form, form,
    domainGradient_ofSeed, domainGradient_ofSeed, domainGradient_ofSeed, domainGradient_ofSeed,
    green_inner, green_inner, ← PrimeHeckeCoreLaplacian.operator_value,
    ← PrimeHeckeCoreLaplacian.operator_lapValue]
  exact (PrimeHeckeSymmetry.operator_symmetric p hpq χ _ _).symm

lemma closed_energy (χ : DirichletCharacter ℂ q)
    (f g : FormDomain (character χ) (norm_character χ)) :
    closedEnergy (character χ) (norm_character χ) (twistedFormMap p hpq χ f) g =
      closedEnergy (character χ) (norm_character χ) f (twistedFormMap p hpq χ g) :=
  OriginalFormIntertwining.energy_of_core _ _ _ _ (twistedFormMap_test p hpq χ)
    (test_energy p hpq χ) f g

end DirichletWeylBound.PrimeHeckeFormDomain
