module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeCompactSeeds
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicDirichletForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeTestCore
open HyperbolicQuotient EffectiveNebentypus WeightedGradientL2 WeightedTestForm
open AutomorphicDirichletForm FrickeCompactSeeds CompactQuotientL2
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma gradient_norm (φ : SmoothSeed) :
    ‖gradient (character (χ⁻¹)) (norm_character (χ⁻¹)) (seed q φ)‖=
      ‖gradient (character χ) (norm_character χ) φ‖ := by
  have hi : inner ℂ (gradient (character (χ⁻¹)) (norm_character (χ⁻¹)) (seed q φ))
      (gradient (character (χ⁻¹)) (norm_character (χ⁻¹)) (seed q φ)) =
      inner ℂ (gradient (character χ) (norm_character χ) φ)
        (gradient (character χ) (norm_character χ) φ) := by
    rw [green_inner,green_inner,←operator_value,←operator_lapValue]
    exact (OriginalFricke.isometry χ).inner_map_map _ _
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hi
  have hr : ‖gradient (character (χ⁻¹)) (norm_character (χ⁻¹)) (seed q φ)‖^2 =
      ‖gradient (character χ) (norm_character χ) φ‖^2 := by exact_mod_cast hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr

lemma mem_test {F : DomainL2 q} (hF : F ∈ testDomain (character χ) (norm_character χ)) :
    OriginalFricke.operator χ F ∈ testDomain (character (χ⁻¹)) (norm_character (χ⁻¹)) := by
  obtain ⟨φ,rfl⟩ := hF
  exact ⟨seed q φ,(operator_value χ φ).symm⟩

/-- Actual original compact test transport between the two nebentypus spaces. -/
def testMap : testDomain (character χ) (norm_character χ) →ₗ[ℂ]
    testDomain (character (χ⁻¹)) (norm_character (χ⁻¹)) where
  toFun F := ⟨OriginalFricke.operator χ F.val,mem_test χ F.property⟩
  map_add' F G := Subtype.ext (map_add (OriginalFricke.operator χ) F.val G.val)
  map_smul' c F := Subtype.ext (map_smul (OriginalFricke.operator χ) c F.val)

lemma testMap_value (F : testDomain (character χ) (norm_character χ)) :
    (testMap χ F).val=OriginalFricke.operator χ F.val := rfl

lemma testMap_ofSeed (φ : SmoothSeed) :
    testMap χ (ofSeed (character χ) (norm_character χ) φ)=
      ofSeed (character (χ⁻¹)) (norm_character (χ⁻¹)) (seed q φ) :=
  Subtype.ext (operator_value χ φ)

lemma domainGradient_norm (F : testDomain (character χ) (norm_character χ)) :
    ‖domainGradient (character (χ⁻¹)) (norm_character (χ⁻¹)) (testMap χ F)‖=
      ‖domainGradient (character χ) (norm_character χ) F‖ := by
  obtain ⟨φ,hφ⟩ := F.property
  have he : F=ofSeed (character χ) (norm_character χ) φ := Subtype.ext hφ.symm
  rw [he,testMap_ofSeed,domainGradient_ofSeed,domainGradient_ofSeed]
  exact gradient_norm χ φ

end DirichletWeylBound.FrickeTestCore
