module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionFormDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFormIntertwining

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionLaplacian
open CompactQuotientL2 EffectiveNebentypus WeightedTestForm WeightedGradientL2
open AutomorphicDirichletForm AutomorphicClosedForm ReflectionTestCore ReflectionFormDomain
open ReflectionCompactSeeds AutomorphicVariationalResolvent
variable {q : ℕ} (χ : DirichletCharacter ℂ q)
local notation "ρ" => character χ
local notation "hρ" => norm_character χ

lemma test_energy (x y : testDomain ρ hρ) :
    form ρ hρ (testMap χ x) y = form ρ hρ x (testMap χ y) := by
  obtain ⟨φ,hφ⟩ := x.property
  obtain ⟨ψ,hψ⟩ := y.property
  have hx : x=ofSeed ρ hρ φ := Subtype.ext hφ.symm
  have hy : y=ofSeed ρ hρ ψ := Subtype.ext hψ.symm
  rw [hx,hy,testMap_ofSeed,testMap_ofSeed]
  simp only [form,domainGradient_ofSeed]
  rw [green_inner,green_inner,←operator_lapValue,←operator_value]
  exact (OriginalReflection.symmetric χ _ _).symm

/-- Reflection symmetry of the actual original closed energy follows from its dense compact core. -/
lemma energy (u v : FormDomain ρ hρ) :
    closedEnergy ρ hρ (formMap χ u) v = closedEnergy ρ hρ u (formMap χ v) :=
  OriginalFormIntertwining.energy_of_core ρ hρ (formMap χ) (testMap χ)
    (formMap_test χ) (test_energy χ) u v

lemma resolvent_commute (lam : ℝ) (hlam : 0<lam) (F : DomainL2 q) :
    OriginalReflection.operator χ (resolvent ρ hρ lam hlam F) =
      resolvent ρ hρ lam hlam (OriginalReflection.operator χ F) :=
  OriginalFormIntertwining.resolvent_commute ρ hρ (OriginalReflection.operator χ)
    (formMap χ) (inclusion_formMap χ) (OriginalReflection.symmetric χ) (energy χ) lam hlam F

variable [NeZero q]

lemma baseResolvent_commute (F : DomainL2 q) :
    OriginalReflection.operator χ (AutomorphicLaplacian.baseResolvent ρ hρ F) =
      AutomorphicLaplacian.baseResolvent ρ hρ (OriginalReflection.operator χ F) :=
  resolvent_commute χ 1 zero_lt_one F

lemma preserves (F : AutomorphicLaplacian.Domain ρ hρ) :
    ∃ hF : OriginalReflection.operator χ F.val ∈ AutomorphicLaplacian.Domain ρ hρ,
      AutomorphicLaplacian.laplacian ρ hρ ⟨OriginalReflection.operator χ F.val,hF⟩ =
        OriginalReflection.operator χ (AutomorphicLaplacian.laplacian ρ hρ F) :=
  OriginalFormIntertwining.laplacian_preserves ρ hρ (OriginalReflection.operator χ)
    (formMap χ) (inclusion_formMap χ) (OriginalReflection.symmetric χ) (energy χ) F

/-- Actual reflection on the original unbounded Laplacian domain. -/
def domainMap : AutomorphicLaplacian.Domain ρ hρ →ₗ[ℂ] AutomorphicLaplacian.Domain ρ hρ where
  toFun F := ⟨OriginalReflection.operator χ F.val,(preserves χ F).choose⟩
  map_add' F G := Subtype.ext (map_add (OriginalReflection.operator χ) F.val G.val)
  map_smul' c F := Subtype.ext (map_smul (OriginalReflection.operator χ) c F.val)

lemma domainMap_value (F : AutomorphicLaplacian.Domain ρ hρ) :
    (domainMap χ F).val = OriginalReflection.operator χ F.val := rfl

lemma laplacian_commute (F : AutomorphicLaplacian.Domain ρ hρ) :
    AutomorphicLaplacian.laplacian ρ hρ (domainMap χ F) =
      OriginalReflection.operator χ (AutomorphicLaplacian.laplacian ρ hρ F) :=
  (preserves χ F).choose_spec

lemma domainMap_involutive (F : AutomorphicLaplacian.Domain ρ hρ) :
    domainMap χ (domainMap χ F)=F :=
  Subtype.ext (OriginalReflection.operator_involutive χ F.val)

lemma eigenvector (F : AutomorphicLaplacian.Domain ρ hρ) (lam : ℝ)
    (hF : AutomorphicLaplacian.laplacian ρ hρ F = (lam:ℂ) • F.val) :
    AutomorphicLaplacian.laplacian ρ hρ (domainMap χ F) = (lam:ℂ) • (domainMap χ F).val := by
  rw [laplacian_commute,hF,map_smul,domainMap_value]

end DirichletWeylBound.ReflectionLaplacian
