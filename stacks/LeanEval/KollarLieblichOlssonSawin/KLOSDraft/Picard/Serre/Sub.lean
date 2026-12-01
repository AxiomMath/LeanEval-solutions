module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Gen

set_option maxSynthPendingDepth 3

/-!
# Sections vanishing on `T` vanish on every closed `Z ⊆ T`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace KLOS.Serre

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem resSec_comp_eq_zero {A W : Scheme.{u}} (j : A ⟶ W) (ι : W ⟶ X) (M : X.Modules)
    (s : Γ(M, ⊤)) (h : resSec ι M s = 0) : resSec (j ≫ ι) M s = 0 := by
  have h' : Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection ι M s = 0 := h
  have := Stacks.AlgebraicGeometry.PullbackUnit.pullbackComp_hom_pullbackSection j ι M s
  rw [h'] at this
  refine Eq.trans this.symm ?_
  have z : Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection j
      ((Scheme.Modules.pullback ι).obj M) 0 = 0 := by
    unfold Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection
    exact map_zero _
  rw [z]
  exact map_zero _

/-- Sections vanishing on `T` vanish on every closed `Z ⊆ T`. -/
theorem restrictionMap_eq_zero_of_mem_sectionsVanishingOn (f : X ⟶ Spec (.of k)) (T Z : Set X)
    (hT : IsClosed T) (hZ : IsClosed Z) (hZT : Z ⊆ T) (M : X.Modules)
    (s : Stacks.Bertini.globalSections k f M) (hs : s ∈ sectionsVanishingOn f T hT M) :
    Stacks.SectionsVanishingOnSubscheme.restrictionMap k f (redIdeal Z hZ) M s = 0 := by
  have hle : redIdeal T hT ≤ redIdeal Z hZ := by
    rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    show (⟨Z, hZ⟩ : TopologicalSpace.Closeds X) ≤ (redIdeal T hT).support
    intro x hx
    have : x ∈ ((redIdeal T hT).support : Set X) := by
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hZT hx
    exact this
  have hs0 := (mem_sectionsVanishingOn_iff f T hT M s).1 hs
  have key := resSec_comp_eq_zero (Scheme.IdealSheafData.inclusion hle) (redIdeal T hT).subschemeι
    M (show Γ(M, ⊤) from s) hs0
  rw [Scheme.IdealSheafData.inclusion_subschemeι] at key
  rw [← restrictionMap_apply_eq_resSec] at key
  exact key

end KLOS.Serre

end
