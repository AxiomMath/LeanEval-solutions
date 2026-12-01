module

public import StacksFrontier.AlgebraicGeometry.ChartImmersionFinish.Basic

set_option maxSynthPendingDepth 3

/-!
# Ratios generate the sections of the charts (variant of `Stacks.ChartImmersionFinish.chartImmersion`)

The proof of `Stacks.ChartImmersionFinish.chartImmersion` (StacksDraft, AxiomMath/stacks-project)
establishes, before concluding that the pinned morphism is an immersion, that on each chart of a
covering part of its family the ratios together with the base sections generate the chart's
sections.  This file re-runs that proof and keeps this intermediate conclusion.  The proof text is
copied from `ChartImmersionFinish/Basic.lean` (same repository; only the final lines differ).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open Stacks.ChartImmersionFinish

universe u

namespace KLOS.Serre


attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
attribute [local instance] MvPolynomial.gradedAlgebra


variable {X S : Scheme.{u}}

theorem exists_ratio_generation (f : X ⟶ S) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
    (hft : LocallyOfFiniteType f) :
    ∃ (N₁ : ℕ) (M : ℕ) (s₂ : Fin (M + 1) → Γ(tensorPowModule X L (N₁ : ℤ), ⊤)),
      1 ≤ N₁ ∧ GeneratesStalks s₂ ∧ ∀ x : X, ∃ (j : Fin (M + 1)) (V : S.Opens)
        (hle : nvCover s₂ j ≤ f ⁻¹ᵁ V), x ∈ nvCover s₂ j ∧ IsAffineOpen (nvCover s₂ j) ∧
        ∀ y : Γ(X, nvCover s₂ j), y ∈ Subring.closure
          (Set.range (fun r => (f.appLE V (nvCover s₂ j) hle).hom r) ∪ Set.range (ratio s₂ j)) := by
  classical
  obtain ⟨N₀, m, s₀, hN₀, hgen₀, haff₀, hover⟩ :=
    Stacks.AmpleChartsOverBase.exists_generating_family_finiteType_of_isAmple L hL f
  choose V hVaff hle₀ hFT using hover
  choose t ht using fun i => exists_finset_forall_mem_closure _ (hFT i)
  choose a ha using fun i =>
    Stacks.AmpleFiniteAvoidance.exists_powSections_nvLocus_eq L N₀ (s₀ i)
  have hcov₀ : ∀ {U : Fin (m + 1) → X.Opens}, (∀ i, U i = nvCover s₀ i) → ∀ x : X, ∃ i, x ∈ U i :=
    fun hU x => (exists_mem_nvCover_of_generatesStalks s₀ hgen₀ x).imp fun i hi => (hU i).ge hi
  have hUa : ∀ i, Stacks.AmpleFiniteAvoidance.nvOpen L (a i) = nvCover s₀ i := by
    intro i
    refine TopologicalSpace.Opens.ext ?_
    rw [Stacks.AmpleFiniteAvoidance.coe_nvOpen, ha i,
      Stacks.NonvanishingOpen.coe_nonvanishingOpen]
  obtain ⟨N₁, s₁, hnv, hN₁, hgen₁, hr⟩ :=
    Stacks.ChartDegreeEqualisation.exists_family_ratio_eq L hL hN₀ a
      (hcov₀ hUa)
      (fun i (j : {x : Γ(X, nvCover s₀ i) // x ∈ t i}) => resO (hUa i).le (j : Γ(X, nvCover s₀ i)))
  obtain ⟨M, ⟨eqv⟩⟩ : ∃ M : ℕ,
      Nonempty ((Fin (m + 1) ⊕ (Σ i, {x : Γ(X, nvCover s₀ i) // x ∈ t i})) ≃ Fin M) :=
    ⟨_, ⟨Finite.equivFin _⟩⟩
  obtain ⟨s₂, hφ⟩ : ∃ s₂ : Fin (M + 1) → Γ(tensorPowModule X L (N₁ : ℤ), ⊤),
      ∀ q, s₂ (eqv q).castSucc = s₁ q :=
    ⟨Fin.lastCases 0 fun k => s₁ (eqv.symm k), fun q => by
      simp only [Fin.lastCases_castSucc, Equiv.symm_apply_apply]⟩
  have hW : ∀ i, nvCover s₂ (eqv (Sum.inl i)).castSucc = nvCover s₀ i := fun i =>
    (nvCover_reindex s₁ s₂ (fun q => (eqv q).castSucc) hφ (Sum.inl i)).trans
      ((hnv i).trans (hUa i))
  have hcov₂ := hcov₀ hW
  have hle₂ : ∀ i, nvCover s₂ (eqv (Sum.inl i)).castSucc ≤ f ⁻¹ᵁ V i := fun i =>
    (hW i).le.trans (hle₀ i)
  have hgen₂ : GeneratesStalks s₂ :=
    Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem s₂ fun x =>
      (hcov₂ x).elim fun i hi => ⟨_, hi⟩
  refine ⟨N₁, M, s₂, hN₁, hgen₂, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hcov₂ x
  refine ⟨(eqv (Sum.inl i)).castSucc, V i, hle₂ i, hi, by rw [hW i]; exact haff₀ i, ?_⟩
  intro y
  refine forall_mem_closure_chart (hW i) (hle₀ i) (hle₂ i) (ht i) ?_ y
  rintro z ⟨w, hw, rfl⟩
  refine ⟨(eqv (Sum.inr (Sigma.mk i ⟨w, hw⟩))).castSucc, ?_⟩
  rw [ratio_reindex s₁ s₂ (fun q => (eqv q).castSucc) hφ (Sum.inl i)
    (Sum.inr (Sigma.mk i ⟨w, hw⟩)), hr i ⟨w, hw⟩]
  simp only [resO_resO]

end KLOS.Serre

end
