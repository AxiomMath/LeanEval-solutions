module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeFormEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeLaplacian
open CompactQuotientL2 EffectiveNebentypus AutomorphicClosedForm AutomorphicVariationalResolvent
open FrickeFormDomain FrickeFormInverse FrickeFormEnergy
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
local notation "ρ" => character χ
local notation "hρ" => norm_character χ
local notation "σ" => character (χ⁻¹)
local notation "hσ" => norm_character (χ⁻¹)

lemma inner_inverse (x y : DomainL2 q) :
    inner ℂ (OriginalFricke.operator (χ⁻¹) x) y=inner ℂ x (OriginalFricke.operator χ y) := by
  simpa only [inv_inv] using OriginalFricke.inner_adjoint (χ⁻¹) x y

lemma solution_intertwine (lam : ℝ) (hlam : 0<lam) (F : DomainL2 q) :
    formMap χ (solution ρ hρ lam hlam F)=solution σ hσ lam hlam (OriginalFricke.operator χ F) := by
  apply (existsUnique_solution σ hσ lam hlam (OriginalFricke.operator χ F)).unique
  · intro v
    have h := variational ρ hρ lam hlam F (inverse χ v)
    rw [inclusion_inverse,inner_inverse,inner_inverse] at h
    rw [inclusion_formMap,energy_adjoint]
    exact h
  · exact variational σ hσ lam hlam (OriginalFricke.operator χ F)

/-- Every positive ORIGINAL resolvent is intertwined by the genuine opposite-character Fricke isometry. -/
lemma resolvent_intertwine (lam : ℝ) (hlam : 0<lam) (F : DomainL2 q) :
    OriginalFricke.operator χ (resolvent ρ hρ lam hlam F)=
      resolvent σ hσ lam hlam (OriginalFricke.operator χ F) := by
  rw [←inclusion_solution,←inclusion_formMap,solution_intertwine]
  rfl

lemma preserves (F : AutomorphicLaplacian.Domain ρ hρ) :
    ∃ hF : OriginalFricke.operator χ F.val ∈ AutomorphicLaplacian.Domain σ hσ,
      AutomorphicLaplacian.laplacian σ hσ ⟨OriginalFricke.operator χ F.val,hF⟩=
        OriginalFricke.operator χ (AutomorphicLaplacian.laplacian ρ hρ F) := by
  have h := AutomorphicLaplacian.of_form σ hσ (formMap χ (AutomorphicLaplacian.formLift ρ hρ F))
    (OriginalFricke.operator χ (AutomorphicLaplacian.laplacian ρ hρ F)) (by
      intro v
      rw [energy_adjoint,AutomorphicLaplacian.form_identity,inclusion_inverse,inner_inverse])
  simpa only [inclusion_formMap,AutomorphicLaplacian.inclusion_lift] using h

/-- The Fricke action on the unchanged original unbounded domains, with target character inverted. -/
def domainMap : AutomorphicLaplacian.Domain ρ hρ →ₗ[ℂ] AutomorphicLaplacian.Domain σ hσ where
  toFun F := ⟨OriginalFricke.operator χ F.val,(preserves χ F).choose⟩
  map_add' F G := Subtype.ext (map_add (OriginalFricke.operator χ) F.val G.val)
  map_smul' c F := Subtype.ext (map_smul (OriginalFricke.operator χ) c F.val)

lemma domainMap_value (F : AutomorphicLaplacian.Domain ρ hρ) :
    (domainMap χ F).val=OriginalFricke.operator χ F.val := rfl

lemma laplacian_intertwine (F : AutomorphicLaplacian.Domain ρ hρ) :
    AutomorphicLaplacian.laplacian σ hσ (domainMap χ F)=
      OriginalFricke.operator χ (AutomorphicLaplacian.laplacian ρ hρ F) :=
  (preserves χ F).choose_spec

lemma eigenvector (F : AutomorphicLaplacian.Domain ρ hρ) (lam : ℝ)
    (hF : AutomorphicLaplacian.laplacian ρ hρ F=(lam:ℂ) • F.val) :
    AutomorphicLaplacian.laplacian σ hσ (domainMap χ F)=(lam:ℂ) • (domainMap χ F).val := by
  rw [laplacian_intertwine,hF,map_smul,domainMap_value]

end DirichletWeylBound.FrickeLaplacian
