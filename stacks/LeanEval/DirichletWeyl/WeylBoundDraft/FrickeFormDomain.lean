module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeTestCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeCoreGraphExtension
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicClosedForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeFormDomain
open CompactQuotientL2 EffectiveNebentypus WeightedTestForm AutomorphicDirichletForm
open AutomorphicClosedForm FrickeTestCore
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
local notation "ρ" => character χ
local notation "hρ" => norm_character χ
local notation "σ" => character (χ⁻¹)
local notation "hσ" => norm_character (χ⁻¹)

lemma core_norm (u : testDomain ρ hρ) :
    ‖testInclusion σ hσ (testMap χ u)‖=‖testInclusion ρ hρ u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [graph_norm,graph_norm,inclusion_test,inclusion_test,gradient_test,gradient_test,
    testMap_value,domainGradient_norm]
  have hv : ‖OriginalFricke.operator χ u.val‖=‖u.val‖ := OriginalFricke.norm_value χ u.val
  rw [hv]

lemma core_bound (u : testDomain ρ hρ) :
    ‖testInclusion σ hσ (testMap χ u)‖ ≤ 1 * ‖testInclusion ρ hρ u‖ := by rw [core_norm,one_mul]

/-- The genuine cross-character Fricke action on the ORIGINAL closed form domains. -/
def formMap : FormDomain ρ hρ →L[ℂ] FormDomain σ hσ :=
  FrickeCoreGraphExtension.extension _ _ _ _ (testMap χ)

lemma formMap_test (u : testDomain ρ hρ) :
    formMap χ (testInclusion ρ hρ u)=testInclusion σ hσ (testMap χ u) :=
  FrickeCoreGraphExtension.extension_core _ _ _ _ (testMap χ) 1 (core_bound χ) u

lemma inclusion_formMap (u : FormDomain ρ hρ) :
    inclusion σ hσ (formMap χ u)=OriginalFricke.operator χ (inclusion ρ hρ u) :=
  FrickeCoreGraphExtension.value_extension _ _ _ _ (testMap χ) (OriginalFricke.operator χ)
    (testMap_value χ) 1 (core_bound χ) u

lemma norm_formMap_le : ‖formMap χ‖ ≤ 1 :=
  FrickeCoreGraphExtension.norm_extension_le _ _ _ _ (testMap χ) 1 zero_le_one (core_bound χ)

lemma norm_formMap (u : FormDomain ρ hρ) : ‖formMap χ u‖=‖u‖ := by
  have he : (fun x : FormDomain ρ hρ => ‖formMap χ x‖)=(fun x => ‖x‖) := by
    apply (tests_dense_graphNorm ρ hρ).equalizer (by fun_prop) (by fun_prop)
    funext x
    exact (congrArg norm (formMap_test χ x)).trans (core_norm χ x)
  exact congrFun he u

end DirichletWeylBound.FrickeFormDomain
