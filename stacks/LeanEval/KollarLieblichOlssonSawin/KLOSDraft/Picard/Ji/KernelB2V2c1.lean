module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2c
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd

set_option maxSynthPendingDepth 3

/-!
# (C1) Charts of `ℙᵐ` pull back to non-vanishing opens

`piota σ f : U ⟶ Proj k[x₀..x_m]` is `graphMap σ f` followed by the comparison isomorphism
`ℙᵐ_k ≅ Proj k[x]`.  We record (C1) the chart `D₊(x_j)` pulls back to the non-vanishing open of
`σ_j`, and (C2) the generic relation `σ_j = (x_j/x_a)(φ) · σ_a` in the generic stalk of `L`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

open KLOS.Neron Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace
  TopologicalSpace

namespace KLOS.Ji.V2

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- **(C1)** the chart `D₊(x_j)` pulls back to the non-vanishing locus of `σ_j`. -/
theorem mem_nvCover_iff_notMem_pt (u : (baseFreeOpen σ : Scheme.{u})) (j : Fin (m + 1)) :
    (baseFreeOpen σ).ι u ∈ Stacks.ProjectiveFromSections.nvCover σ j ↔
      (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k) ∉ pt (piota σ f) u := by
  classical
  let U := baseFreeOpen σ
  let s' : Fin (m + 1) → Γ((Scheme.Modules.pullback U.ι).obj L, ⊤) :=
    fun l => pullbackGlobalSections U.ι L (σ l)
  have hs := generatesStalks_baseFreeOpen σ
  have hφ : graphMap σ f = toProjectiveSpaceOver s' hs (U.ι ≫ f) := rfl
  set gU : U.toScheme ⟶ projectiveSpaceAtUniverse.{u} m :=
    graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) with hgU
  have F1 : ∀ k', (nvCover s' k').ι ≫ gU =
      toProjectiveSpaceAtUniverse (chartRatio s' k') (span_range_chartRatio s' k') := fun k' => by
    rw [hgU, hφ]
    exact ι_toProjectiveSpaceOver s' hs (U.ι ≫ f) k'
  have F2 : gU ⁻¹ᵁ chartOpen m j = nvCover s' j :=
    Stacks.AmpleImmersionReduction.preimage_standardChart s' hs (graphMap σ f) F1 j
  have F4 : nvCover s' j = U.ι ⁻¹ᵁ nvCover σ j :=
    Stacks.RatioPullback.nvOpen_pullbackGlobalSections U.ι L (σ j)
  have hψ := Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom k m
  have e : piota σ f ≫ Proj.map (Stacks.AlgebraicGeometry.ProjPolyChart.integralGradedHom k m) hψ
      = gU := by
    have : (pnE k m).inv ≫ Proj.map (Stacks.AlgebraicGeometry.ProjPolyChart.integralGradedHom k m) hψ
        = projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) := by
      rw [Iso.inv_comp_eq]
      show _ = Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k m ≫ CategoryTheory.Limits.pullback.snd _ _
      rw [Stacks.AlgebraicGeometry.ProjPolyChart.projCompare_snd,
        Stacks.AlgebraicGeometry.ProjBaseChange.coordinateProjMap_eq_projMap]
    rw [piota, Category.assoc, this]
  have key : (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k) ∉ pt (piota σ f) u ↔
      gU u ∈ chartOpen m j := by
    have h1 : gU u = Proj.map (Stacks.AlgebraicGeometry.ProjPolyChart.integralGradedHom k m) hψ
        ((piota σ f) u) := by
      rw [← e]; exact Scheme.Hom.comp_apply _ _ _
    rw [h1]
    have h2 := Proj.map_preimage_basicOpen (Stacks.AlgebraicGeometry.ProjPolyChart.integralGradedHom k m)
      hψ (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
    rw [integralGradedHom_X] at h2
    have h3 : (piota σ f) u ∈ Proj.map (Stacks.AlgebraicGeometry.ProjPolyChart.integralGradedHom k m) hψ ⁻¹ᵁ
          chartOpen m j ↔ (piota σ f) u ∈
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
            (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k) := by
      rw [h2]
    have h4 := Proj.mem_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
      (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k) ((piota σ f) u)
    exact h4.symm.trans h3.symm
  rw [key]
  have : gU u ∈ chartOpen m j ↔ u ∈ gU ⁻¹ᵁ chartOpen m j := Iff.rfl
  rw [this, F2, F4]
  rfl

end KLOS.Ji.V2

end
