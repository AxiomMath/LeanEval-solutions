module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Ample.Defs
public import StacksFrontier.AlgebraicGeometry.ChartImmersionFinish.Consequences
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreImmersion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Embed.OverBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Embed.Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Embed.Immersion
public import StacksFrontier.AlgebraicGeometry.ClosedSubschemeProjectiveSpace.Basic

set_option maxSynthPendingDepth 3

/-!
# Adding a section to a very ample linear system

If `M ≅ i^*𝒪(1)` for a closed immersion `i : Y → ℙⁿ_K` and `σ ∈ Γ(Y, M)`, then
`(t₀,…,tₙ,σ)` (with `tᵢ = i^*xᵢ`) generate `M`, define `φ : Y → ℙⁿ⁺¹_K` (Stacks 01NE), and
`pr ∘ φ = i` for the linear projection `pr` from `[0:…:0:1]`, so `φ` is an immersion (07RK), closed
as `Y` is proper (01W6), and `φ⁻¹(V₊(xₙ₊₁)) = Z(σ)` since `φ^*xₙ₊₁ = σ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample Stacks.AmpleProjectiveImmersion
  CategoryTheory.Limits Stacks.Chow

universe u

namespace KLOS.Bertini.Hartshorne.Embed

attribute [local instance] MvPolynomial.gradedAlgebra

open PN

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

open Stacks.ProjectiveFromSections Stacks.ClosedSubschemeProjectiveSpace
  Stacks.ProjectiveSpaceChartRatio

variable {K : Type u} [Field K] {Y : Scheme.{u}} {M : Y.Modules} [IsInvertibleModule Y M] {n : ℕ}

/-- **(E3)** If `M ≅ i^*𝒪(1)` for `i : Y → ℙⁿ_K` over `K`, then `i` is the morphism attached to
the generating family `tₖ = ψ⁻¹(i^*Tₖ)` of `M` (Stacks 01ND; `eq_toProjectiveSpaceOver_iff` in later Stacks versions). -/
theorem exists_generating_eq (g : Y ⟶ Spec (.of K))
    (i : Y ⟶ projectiveSpaceOver n (Spec (.of K)))
    (hi : i ≫ pullback.fst (terminal.from (Spec (.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} n)) = g)
    (ψ : M ≅ (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n (Spec (.of K)))) :
    ∃ (t : Fin (n + 1) → Γ(M, ⊤)) (ht : GeneratesStalks t), i = toProjectiveSpaceOver t ht g := by
  obtain ⟨t, ht, h⟩ := Stacks.AmpleFibreNeighbourhood.exists_generatesStalks_eq_toProjectiveSpaceOver
    g M i hi ψ
  exact ⟨t, ht, h.symm⟩

/-- **(E2a)** Adding a section to a generating family keeps it generating. -/
theorem generatesStalks_snoc {t : Fin (n + 1) → Γ(M, ⊤)} (ht : GeneratesStalks t) (σ : Γ(M, ⊤)) :
    GeneratesStalks (Fin.snoc (α := fun _ => Γ(M, ⊤)) t σ) := by
  intro x w
  obtain ⟨T, r, hw⟩ := ht x w
  refine ⟨T.map Fin.castSuccEmb, Fin.snoc (α := fun _ => Y.presheaf.stalk x)
    r 0, ?_⟩
  rw [hw, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **(E2b)** If the morphism attached to `(t₀,…,tₙ)` is an immersion then so is the one attached
to `(t₀,…,tₙ,σ)`: on the open `Y_{tₖ}` (which cover `Y`) the latter is the former followed by
the graph section `𝔸ⁿ → 𝔸ⁿ⁺¹`; equivalently the former is the latter followed by the projection
from `[0:…:0:1]` on `ℙⁿ⁺¹ ∖ {pt}`, and an immersion is detected by composing with a separated
morphism (07RK).  -/
theorem isImmersion_toProjectiveSpaceOver_snoc (g : Y ⟶ Spec (.of K))
    {t : Fin (n + 1) → Γ(M, ⊤)} (ht : GeneratesStalks t) (σ : Γ(M, ⊤))
    [IsImmersion (toProjectiveSpaceOver t ht g)] :
    IsImmersion (toProjectiveSpaceOver (Fin.snoc (α := fun _ => Γ(M, ⊤)) t σ)
      (generatesStalks_snoc ht σ) g) := by
  exact isImmersion_toProjectiveSpaceOver_of_castSucc g _ ht (fun k => by simp)

/-- **(E1)** The preimage of the hyperplane `V₊(Xₙ₊₁)` under the morphism attached to
`(s₀,…,sₙ₊₁)` is the zero scheme of the last section (`φ^*Tₙ₊₁ = sₙ₊₁`,
`eq_toProjectiveSpaceOver_iff`), read through the comparison `ℙⁿ⁺¹_K ≅ Proj K[X₀..Xₙ₊₁]`. -/
theorem mem_support_zeroScheme_iff (g : Y ⟶ Spec (.of K)) {s : Fin (n + 2) → Γ(M, ⊤)}
    (hs : GeneratesStalks s) (y : Y) :
    y ∈ (zeroSchemeOfSection Y M (s (Fin.last (n + 1)))).support ↔
      (toProjectiveSpaceOver s hs g ≫ (comparisonIso K (n + 1)).hom).base y ∈
        projZeroLocus K (n + 2) (Ideal.span {MvPolynomial.X (Fin.last (n + 1))}) := by
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M :=
    (inferInstance : AlgebraicGeometry.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property M)
  have h1 : y ∈ Stacks.Ample.nonvanishingLocus M (s (Fin.last (n + 1))) ↔
      y ∉ (zeroSchemeOfSection Y M (s (Fin.last (n + 1)))).supportSet :=
    AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M _ y
  have h2 : y ∈ Stacks.ProjectiveFromSections.nvCover s (Fin.last (n + 1)) ↔
      y ∈ Stacks.Ample.nonvanishingLocus M (s (Fin.last (n + 1))) := by
    exact Iff.rfl
  have h4 : ∀ p : ProjectiveSpectrum (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K (n + 1)),
      p ∈ Proj.basicOpen (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K (n + 1))
          (MvPolynomial.X (Fin.last (n + 1))) ↔
        p ∉ projZeroLocus K (n + 2) (Ideal.span {MvPolynomial.X (Fin.last (n + 1))}) := by
    intro p
    show MvPolynomial.X (Fin.last (n + 1)) ∉ p.asHomogeneousIdeal ↔
      ¬ p ∈ ProjectiveSpectrum.zeroLocus _ _
    rw [ProjectiveSpectrum.mem_zeroLocus]
    exact not_congr (Ideal.span_singleton_le_iff_mem p.asHomogeneousIdeal.toIdeal).symm
  have h3 : y ∈ Stacks.ProjectiveFromSections.nvCover s (Fin.last (n + 1)) ↔
      (toPolynomialModel s hs g).base y ∉
        projZeroLocus K (n + 2) (Ideal.span {MvPolynomial.X (Fin.last (n + 1))}) := by
    have hpre := preimage_basicOpen_toPolynomialModel s hs g (Fin.last (n + 1))
    have e : y ∈ nvCover s (Fin.last (n + 1)) ↔ y ∈ toPolynomialModel s hs g ⁻¹ᵁ
        Proj.basicOpen (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K (n + 1))
          (MvPolynomial.X (Fin.last (n + 1))) := by rw [hpre]
    exact e.trans (h4 ((toPolynomialModel s hs g).base y))
  have key : y ∉ (zeroSchemeOfSection Y M (s (Fin.last (n + 1)))).supportSet ↔
      (toPolynomialModel s hs g).base y ∉
        projZeroLocus K (n + 2) (Ideal.span {MvPolynomial.X (Fin.last (n + 1))}) :=
    h1.symm.trans (h2.symm.trans h3)
  exact (not_not.symm.trans (not_iff_not.2 key)).trans not_not

/-- **Extension of a very ample linear system by one section.**  -/
theorem exists_closedImmersion_hyperplane_of_veryAmple
    (g : Y ⟶ Spec (.of K)) [IsProper g]
    (i : Y ⟶ projectiveSpaceOver n (Spec (.of K))) [IsClosedImmersion i]
    (hi : i ≫ pullback.fst (terminal.from (Spec (.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} n)) = g)
    (ψ : M ≅ (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n (Spec (.of K))))
    (σ : Γ(M, ⊤)) :
    ∃ (m : ℕ) (φ : Y ⟶ Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K m)),
      IsClosedImmersion φ ∧
      ∀ y : Y, y ∈ (zeroSchemeOfSection Y M σ).support ↔
        φ.base y ∈ projZeroLocus K (m + 1) (Ideal.span {MvPolynomial.X (Fin.last m)}) := by
  obtain ⟨t, ht, rfl⟩ := exists_generating_eq g i hi ψ
  have : IsImmersion (toProjectiveSpaceOver t ht g) := inferInstance
  set s' : Fin (n + 2) → Γ(M, ⊤) := Fin.snoc (α := fun _ => Γ(M, ⊤)) t σ with hs'
  have hs'g : GeneratesStalks s' := generatesStalks_snoc ht σ
  have himm := isImmersion_toProjectiveSpaceOver_snoc g ht σ
  have hover : toProjectiveSpaceOver s' hs'g g ≫ pullback.fst (terminal.from (Spec (.of K)))
      (terminal.from (projectiveSpaceAtUniverse.{u} (n + 1))) = g := toProjectiveSpaceOver_fst _ _ _
  have hP : IsProper (projectiveSpaceOver (n + 1) (Spec (.of K)) ↘ Spec (.of K)) :=
    isProper_projectiveSpaceOver (n + 1) _
  have hc : IsClosedImmersion (toProjectiveSpaceOver s' hs'g g) := by
    have : UniversallyClosed (toProjectiveSpaceOver s' hs'g g ≫
        (projectiveSpaceOver (n + 1) (Spec (.of K)) ↘ Spec (.of K))) := by
      have e : toProjectiveSpaceOver s' hs'g g ≫
          (projectiveSpaceOver (n + 1) (Spec (.of K)) ↘ Spec (.of K)) = g := hover
      rw [e]; infer_instance
    have : UniversallyClosed (toProjectiveSpaceOver s' hs'g g) :=
      UniversallyClosed.of_comp_of_isSeparated _
        (projectiveSpaceOver (n + 1) (Spec (.of K)) ↘ Spec (.of K))
    exact IsClosedImmersion.of_isPreimmersion _ (Scheme.Hom.isClosedMap _).isClosed_range
  refine ⟨n + 1, toProjectiveSpaceOver s' hs'g g ≫ (comparisonIso K (n + 1)).hom, inferInstance,
    fun y => ?_⟩
  have h1 := mem_support_zeroScheme_iff g hs'g y
  have hlast : s' (Fin.last (n + 1)) = σ := by simp [hs']
  rw [hlast] at h1
  exact h1

end Monoidal

end KLOS.Bertini.Hartshorne.Embed

end
