module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionCompactSeeds
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicDirichletForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionTestCore
open UpperHalfPlane HyperbolicQuotient EffectiveNebentypus WeightedGradientL2 WeightedTestForm
open AutomorphicDirichletForm ReflectionCompactSeeds CompactQuotientL2
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

lemma gradient_norm (φ : SmoothSeed) :
    ‖gradient (character χ) (norm_character χ) (seed φ)‖=
      ‖gradient (character χ) (norm_character χ) φ‖ := by
  have hi : inner ℂ (gradient (character χ) (norm_character χ) (seed φ))
      (gradient (character χ) (norm_character χ) (seed φ)) =
      inner ℂ (gradient (character χ) (norm_character χ) φ)
        (gradient (character χ) (norm_character χ) φ) := by
    rw [green_inner,green_inner,← operator_value,← operator_lapValue]
    exact (OriginalReflection.isometry χ).inner_map_map _ _
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hi
  have hr : ‖gradient (character χ) (norm_character χ) (seed φ)‖^2 =
      ‖gradient (character χ) (norm_character χ) φ‖^2 := by exact_mod_cast hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr

lemma mem_test {F : DomainL2 q} (hF : F ∈ testDomain (character χ) (norm_character χ)) :
    OriginalReflection.operator χ F ∈ testDomain (character χ) (norm_character χ) := by
  obtain ⟨φ,rfl⟩ := hF
  refine ⟨seed φ,?_⟩
  exact (operator_value χ φ).symm

/-- Actual reflected compact test map, using the original testDomain range. -/
def testMap : testDomain (character χ) (norm_character χ) →ₗ[ℂ]
    testDomain (character χ) (norm_character χ) where
  toFun F := ⟨OriginalReflection.operator χ F.val,mem_test χ F.property⟩
  map_add' F G := Subtype.ext (map_add (OriginalReflection.operator χ) F.val G.val)
  map_smul' c F := Subtype.ext (map_smul (OriginalReflection.operator χ) c F.val)

lemma testMap_value (F : testDomain (character χ) (norm_character χ)) :
    (testMap χ F).val=OriginalReflection.operator χ F.val := rfl

lemma testMap_ofSeed (φ : SmoothSeed) :
    testMap χ (ofSeed (character χ) (norm_character χ) φ)=
      ofSeed (character χ) (norm_character χ) (seed φ) :=
  Subtype.ext (operator_value χ φ)

/-- The genuine compact graph gradient estimate for the closed-form extension, with constant one. -/
lemma domainGradient_norm (F : testDomain (character χ) (norm_character χ)) :
    ‖domainGradient (character χ) (norm_character χ) (testMap χ F)‖=
      ‖domainGradient (character χ) (norm_character χ) F‖ := by
  obtain ⟨φ,hφ⟩ := F.property
  have he : F=ofSeed (character χ) (norm_character χ) φ := Subtype.ext hφ.symm
  rw [he,testMap_ofSeed,domainGradient_ofSeed,domainGradient_ofSeed]
  exact gradient_norm χ φ

end DirichletWeylBound.ReflectionTestCore
