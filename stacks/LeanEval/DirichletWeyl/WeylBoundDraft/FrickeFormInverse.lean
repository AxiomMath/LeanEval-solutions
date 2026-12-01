module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeFormDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeFormInverse
open CompactQuotientL2 EffectiveNebentypus AutomorphicClosedForm AutomorphicDirichletForm
open FrickeFormDomain FrickeTestCore FrickeCompactSeeds WeightedTestForm
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
local notation "ρ" => character χ
local notation "hρ" => norm_character χ
local notation "σ" => character (χ⁻¹)
local notation "hσ" => norm_character (χ⁻¹)

/-- The actual Fricke form map is isometric for the two genuine graph norms. -/
def isometry : FormDomain ρ hρ →ₗᵢ[ℂ] FormDomain σ hσ where
  toLinearMap := (formMap χ).toLinearMap
  norm_map' := norm_formMap χ

lemma test_mem_range (v : testDomain σ hσ) :
    testInclusion σ hσ v ∈ Set.range (formMap χ) := by
  obtain ⟨φ,hφ⟩ := v.property
  have hv : v=ofSeed σ hσ φ := Subtype.ext hφ.symm
  refine ⟨testInclusion ρ hρ (ofSeed ρ hρ (seed q φ)),?_⟩
  rw [formMap_test,testMap_ofSeed,seed_involutive,hv]

lemma denseRange : DenseRange (formMap χ) := by
  apply (tests_dense_graphNorm σ hσ).mono
  rintro _ ⟨v,rfl⟩
  exact test_mem_range χ v

/-- Closed isometric range plus the true target compact core gives genuine surjectivity. -/
lemma surjective : Function.Surjective (formMap χ) := by
  have hc : IsClosed (Set.range (formMap χ)) := (isometry χ).isometry.isClosedEmbedding.isClosed_range
  intro v
  have hv := denseRange χ v
  rwa [hc.closure_eq] at hv

/-- Actual cross-character unitary equivalence of the ORIGINAL form domains. -/
def equivalence : FormDomain ρ hρ ≃ₗᵢ[ℂ] FormDomain σ hσ :=
  LinearIsometryEquiv.ofSurjective (isometry χ) (surjective χ)

/-- The inverse of the actual form isometry; its original-L² value is proved below. -/
def inverse : FormDomain σ hσ →L[ℂ] FormDomain ρ hρ := (equivalence χ).symm.toLinearIsometry.toContinuousLinearMap

lemma inverse_map (u : FormDomain ρ hρ) : inverse χ (formMap χ u)=u :=
  (equivalence χ).symm_apply_apply u

lemma map_inverse (v : FormDomain σ hσ) : formMap χ (inverse χ v)=v :=
  (equivalence χ).apply_symm_apply v

lemma inclusion_inverse (v : FormDomain σ hσ) :
    inclusion ρ hρ (inverse χ v)=OriginalFricke.operator (χ⁻¹) (inclusion σ hσ v) := by
  have h := congrArg (OriginalFricke.operator (χ⁻¹)) (inclusion_formMap χ (inverse χ v))
  rw [map_inverse,OriginalFricke.operator_involutive] at h
  exact h.symm

end DirichletWeylBound.FrickeFormInverse
