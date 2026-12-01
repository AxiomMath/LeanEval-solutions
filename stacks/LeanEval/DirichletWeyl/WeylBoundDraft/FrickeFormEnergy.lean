module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeFormInverse

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeFormEnergy
open CompactQuotientL2 EffectiveNebentypus AutomorphicDirichletForm AutomorphicClosedForm
open WeightedGradientL2 WeightedTestForm FrickeTestCore FrickeFormDomain FrickeFormInverse
open FrickeCompactSeeds
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
local notation "ρ" => character χ
local notation "hρ" => norm_character χ
local notation "σ" => character (χ⁻¹)
local notation "hσ" => norm_character (χ⁻¹)

lemma test_energy (x y : testDomain ρ hρ) :
    form σ hσ (testMap χ x) (testMap χ y)=form ρ hρ x y := by
  obtain ⟨φ,hφ⟩ := x.property
  obtain ⟨ψ,hψ⟩ := y.property
  have hx : x=ofSeed ρ hρ φ := Subtype.ext hφ.symm
  have hy : y=ofSeed ρ hρ ψ := Subtype.ext hψ.symm
  rw [hx,hy,testMap_ofSeed,testMap_ofSeed]
  simp only [form,domainGradient_ofSeed]
  rw [green_inner,green_inner,←operator_value,←operator_lapValue]
  exact (OriginalFricke.isometry χ).inner_map_map _ _

/-- Exact invariance of the two ORIGINAL closed energies follows from the genuine dense test cores. -/
lemma energy_map (u v : FormDomain ρ hρ) :
    closedEnergy σ hσ (formMap χ u) (formMap χ v)=closedEnergy ρ hρ u v := by
  have hc (x : testDomain ρ hρ) :
      (fun v => closedEnergy σ hσ (formMap χ (testInclusion ρ hρ x)) (formMap χ v))=
      (fun v => closedEnergy ρ hρ (testInclusion ρ hρ x) v) := by
    apply (tests_dense_graphNorm ρ hρ).equalizer
    · unfold closedEnergy; fun_prop
    · unfold closedEnergy; fun_prop
    · funext y
      dsimp only [Function.comp_apply]
      rw [formMap_test,formMap_test,energy_test,energy_test]
      exact test_energy χ x y
  have he : (fun u => closedEnergy σ hσ (formMap χ u) (formMap χ v))=
      (fun u => closedEnergy ρ hρ u v) := by
    apply (tests_dense_graphNorm ρ hρ).equalizer
    · unfold closedEnergy; fun_prop
    · unfold closedEnergy; fun_prop
    · funext x
      exact congrFun (hc x) v
  exact congrFun he u

lemma energy_adjoint (u : FormDomain ρ hρ) (v : FormDomain σ hσ) :
    closedEnergy σ hσ (formMap χ u) v=closedEnergy ρ hρ u (inverse χ v) := by
  have h := energy_map χ u (inverse χ v)
  rwa [map_inverse] at h

end DirichletWeylBound.FrickeFormEnergy
