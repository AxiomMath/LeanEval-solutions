module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionTestCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoreGraphExtension
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicClosedForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionFormDomain
open CompactQuotientL2 EffectiveNebentypus WeightedTestForm AutomorphicDirichletForm
open AutomorphicClosedForm ReflectionTestCore
variable {q : ℕ} (χ : DirichletCharacter ℂ q)
local notation "ρ" => character χ
local notation "hρ" => norm_character χ

lemma operator_norm_le : ‖OriginalReflection.operator χ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  change ‖OriginalReflection.value χ F‖ ≤ 1 * ‖F‖
  rw [OriginalReflection.norm_value,one_mul]

lemma core_bound (u : testDomain ρ hρ) :
    ‖testInclusion ρ hρ (testMap χ u)‖ ≤ 1 * ‖testInclusion ρ hρ u‖ :=
  CoreGraphExtension.core_bound _ _ (testMap χ) (OriginalReflection.operator χ)
    (testMap_value χ) 1 zero_le_one (operator_norm_le χ)
    (fun v => by rw [domainGradient_norm χ, one_mul]) u

/-- Reflection lifted to the actual completed gradient graph, using its genuine dense test core. -/
def formMap : FormDomain ρ hρ →L[ℂ] FormDomain ρ hρ :=
  CoreGraphExtension.extension _ _ (testMap χ)

lemma formMap_test (u : testDomain ρ hρ) :
    formMap χ (testInclusion ρ hρ u) = testInclusion ρ hρ (testMap χ u) :=
  CoreGraphExtension.extension_core _ _ (testMap χ) 1 (core_bound χ) u

lemma inclusion_formMap (u : FormDomain ρ hρ) :
    inclusion ρ hρ (formMap χ u) = OriginalReflection.operator χ (inclusion ρ hρ u) :=
  CoreGraphExtension.value_extension _ _ (testMap χ) (OriginalReflection.operator χ)
    (testMap_value χ) 1 (core_bound χ) u

lemma norm_formMap_le : ‖formMap χ‖ ≤ 1 :=
  CoreGraphExtension.norm_extension_le _ _ (testMap χ) 1 zero_le_one (core_bound χ)

lemma formMap_involutive (u : FormDomain ρ hρ) : formMap χ (formMap χ u)=u := by
  apply inclusion_injective ρ hρ
  rw [inclusion_formMap,inclusion_formMap,OriginalReflection.operator_involutive]

lemma norm_formMap (u : FormDomain ρ hρ) : ‖formMap χ u‖=‖u‖ := by
  have hb (v : FormDomain ρ hρ) : ‖formMap χ v‖ ≤ ‖v‖ := by
    calc
      ‖formMap χ v‖ ≤ ‖formMap χ‖ * ‖v‖ := (formMap χ).le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (norm_formMap_le χ) (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  exact le_antisymm (hb u) (by simpa only [formMap_involutive] using hb (formMap χ u))

end DirichletWeylBound.ReflectionFormDomain
