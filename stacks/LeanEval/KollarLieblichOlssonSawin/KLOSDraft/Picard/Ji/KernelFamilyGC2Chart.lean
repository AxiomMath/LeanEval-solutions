module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelGraphRel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedPtsBridge
public import StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.ChartPolynomialOpen

set_option maxSynthPendingDepth 3

/-!
# The standard charts of `ℙᵐ_k` are nonempty
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Ji.GC

open KLOS.MordellWeil.Height

theorem nonempty_preimage_chartOpen (k : Type u) [Field k] (m : ℕ) (j : Fin (m + 1)) :
    Nonempty ↥(projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) ⁻¹ᵁ chartOpen m j) := by
  classical
  have hc : (Pi.single j (1 : k) : Fin (m + 1) → k) ≠ 0 := by
    intro h
    have := congrFun h j
    simp at this
  set t := unitTuple k (Pi.single j (1 : k)) hc
  have F1 : ∀ k', (Stacks.ProjectiveFromSections.nvCover t.coord k').ι ≫
      ptOfCoords (L := k) (n := m) (Pi.single j 1) hc ≫
        projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) =
      Stacks.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse
        (Stacks.ProjectiveFromSections.chartRatio t.coord k')
        (Stacks.ProjectiveFromSections.span_range_chartRatio t.coord k') := fun k' =>
    Stacks.ProjectiveFromSections.ι_toProjectiveSpaceOver t.coord t.generates (𝟙 _) k'
  have F2 := Stacks.AmpleImmersionReduction.preimage_standardChart t.coord t.generates _ F1 j
  have h3 : (default : Spec (.of k)) ∈ Stacks.ProjectiveFromSections.nvCover t.coord j := by
    show _ ∈ Stacks.Ample.nonvanishingLocus _ _
    exact AlgebraicGeometry.ValuativeTriviality.mem_nonvanishingLocus_unitModule_of_isUnit _
      (isUnit_ιG k (a := (Pi.single j (1 : k) : Fin (m + 1) → k) j) (by simp)) _
  rw [← F2] at h3
  exact ⟨⟨_, h3⟩⟩

end KLOS.Ji.GC

end
