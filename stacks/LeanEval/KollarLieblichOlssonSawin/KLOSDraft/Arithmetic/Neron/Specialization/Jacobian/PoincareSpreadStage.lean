module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PoincareSpreadScheme
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Scheme
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare

set_option maxSynthPendingDepth 3

/-!
# Descent of a line bundle to a stage
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.PS

/-- bridge between `Scheme.Modules.pullback` and `pullbackPicardHom` -/
theorem pullbackPicardHom_picardClass_modules {X Y : Scheme.{u}} (φ : X ⟶ Y) (L : Y.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (h' : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      ((Scheme.Modules.pullback φ).obj L)) :
    pullbackPicardHom φ (Y.picardClass L hL) = X.picardClass ((Scheme.Modules.pullback φ).obj L) h' := by
  exact (pullbackPicardHom_picardClass φ L hL).trans rfl

variable {B : Type u} [CommRing B] (S : Submonoid B) (BS : Type u) [CommRing BS] [Algebra B BS]
  [IsLocalization S BS] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of B))
  [QuasiCompact q] [QuasiSeparated q]

/-- **A line bundle on `X_S` comes from some stage `X_s`.** -/
theorem exists_stage_picard (M : (stageCone S BS q).pt.picardGroup) :
    ∃ (i : (Idx S)ᵒᵖ) (N0 : ((stageDiagram S q).obj i).picardGroup),
      pullbackPicardHom ((stageCone S BS q).π.app i) N0 = M := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq
    (stageCone S BS q).pt.presheaf (stageCone S BS q).pt.ringCatIsSheaf M
  have hL' : AlgebraicGeometry.SheafOfModules.IsInvertible (stageCone S BS q).pt.sheaf.obj
      (stageCone S BS q).pt.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hL
  obtain ⟨i, Li, hLi, ⟨e⟩⟩ := Stacks.AlgebraicGeometry.ModuleLimits.exists_isInvertible_pullback_iso_of_isLimit
    (stageDiagram S q) (stageCone S BS q) (isLimitStageCone S BS q) L hL'
  have hLi' : Stacks.SheafOfModules.IsInvertible (stageDiagram S q |>.obj i).presheaf
      ((stageDiagram S q).obj i).ringCatIsSheaf Li :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ Li).2 hLi
  refine ⟨i, ((stageDiagram S q).obj i).picardClass Li hLi', ?_⟩
  have hpb : Stacks.SheafOfModules.IsInvertible (stageCone S BS q).pt.presheaf
      (stageCone S BS q).pt.ringCatIsSheaf
      ((Scheme.Modules.pullback ((stageCone S BS q).π.app i)).obj Li) := by
    have := hLi'
    exact Stacks.RingedSpace.modulePullback_isInvertible
      ((stageCone S BS q).π.app i).toLRSHom.toShHom Li
  rw [pullbackPicardHom_picardClass_modules _ _ hLi' hpb]
  exact ((Scheme.picardClass_eq_iff _ _ _ hpb hL).2 ⟨e.symm⟩)

end KLOS.Neron.Spec.R2.PS

end
