module

public import StacksFrontier.AlgebraicGeometry.ModuleLimits.InvertibleUnconditional
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
public import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.Degree
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.ZeroSchemeIdeal

set_option maxSynthPendingDepth 3

/-!
# Picard groups and cofiltered limits

For a cofiltered diagram of qcqs schemes with affine transition maps and limit cone `c`, the
Picard group of the limit is the colimit of the Picard groups of the stages: every class comes
from a stage, and equality of pullbacks is detected at a later stage. Used to spread out line
bundles in the Jacobian bridge of the Mordell–Weil chain.

## Main results
* `KLOS.MordellWeil.Jacobian.Bridge.PicLimit.picard_spread_surj` : every Picard class on the limit
  is the pullback of a class from some stage.
* `KLOS.MordellWeil.Jacobian.Bridge.PicLimit.picard_spread_inj` : classes at a stage that agree
  on the limit agree at some later stage.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.Picard
  Stacks.AlgebraicGeometry.ModuleLimits

universe v u

namespace KLOS.MordellWeil.Jacobian.Bridge.PicLimit

variable {I : Type u} [Category.{v} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)
  [∀ i : I, CompactSpace (D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]

/-- Picard classes on a cofiltered limit of qcqs schemes with affine transitions come from a stage. -/
theorem picard_spread_surj (hc : IsLimit c) (x : ofScheme c.pt) :
    ∃ (i : I) (y : ofScheme (D.obj i)), schemePullbackClass (c.π.app i) y = x := by
  have hL := (picardRepresentative c.pt.toRingedSpace x).property
  obtain ⟨i, Li, hLi, ⟨e⟩⟩ := exists_isInvertible_pullback_iso_of_isLimit D c hc
    (picardRepresentative c.pt.toRingedSpace x).obj
    (isInvertible_ringCatSheaf_of_isInvertible _ hL)
  refine ⟨i, Stacks.SheafOfModules.picardClass (D.obj i).presheaf (Stacks.RingedSpace.structureIsSheaf _) Li
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ Li).2 hLi), ?_⟩
  refine (pullbackClass_classOf (c.π.app i).toLRSHom.toShHom _ _).trans ?_
  refine Eq.trans ?_ (classOf_picardRepresentative c.pt.toRingedSpace x)
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e.symm⟩

/-- A Picard class that dies on the limit dies at a later stage. -/
theorem picard_spread_inj (hc : IsLimit c) (i : I) (y : ofScheme (D.obj i))
    (h : schemePullbackClass (c.π.app i) y = 0) :
    ∃ (j : I) (e : j ⟶ i), schemePullbackClass (D.map e) y = 0 := by
  have hL := (picardRepresentative (D.obj i).toRingedSpace y).property
  set L := (picardRepresentative (D.obj i).toRingedSpace y).obj with hLdef
  have hL' := isInvertible_ringCatSheaf_of_isInvertible _ hL
  haveI hfp : L.IsFinitePresentation := @Stacks.Divisors.isFinitePresentation_of_isInvertible _ L hL'
  haveI hfpU : (SheafOfModules.unit (D.obj i).ringCatSheaf).IsFinitePresentation :=
    isFinitePresentation_unit _
  have hcl : ∀ (j : I) (e : j ⟶ i), schemePullbackClass (D.map e) y =
      Stacks.SheafOfModules.picardClass (D.obj j).presheaf
        (Stacks.RingedSpace.structureIsSheaf _) ((Stacks.RingedSpace.pullbackFunctor
        (D.map e).toLRSHom.toShHom).obj L)
        (Stacks.RingedSpace.modulePullback_isInvertible_of _ L hL) := by
    intro j e
    conv_lhs => rw [← classOf_picardRepresentative (D.obj i).toRingedSpace y]
    exact pullbackClass_classOf _ L hL
  have h0 := (hcl i (𝟙 i))
  have h1 : Stacks.SheafOfModules.picardClass (c.pt).presheaf
      (Stacks.RingedSpace.structureIsSheaf _) ((Stacks.RingedSpace.pullbackFunctor
        (c.π.app i).toLRSHom.toShHom).obj L)
      (Stacks.RingedSpace.modulePullback_isInvertible_of _ L hL) = 0 := by
    rw [← h]
    conv_rhs => rw [← classOf_picardRepresentative (D.obj i).toRingedSpace y]
    exact (pullbackClass_classOf _ L hL).symm
  obtain ⟨et⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 h1
  obtain ⟨j, e, ⟨m⟩⟩ := exists_iso_pullback_of_isLimit D c hc i L
    (SheafOfModules.unit (D.obj i).ringCatSheaf) hfp hfpU
    ⟨et ≪≫ (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
      (c.π.app i).toLRSHom.toShHom).symm⟩
  refine ⟨j, e, ?_⟩
  rw [hcl j e]
  refine (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).2 ⟨?_⟩
  exact m ≪≫ RingedSpaceModuleAdjunction.modulePullbackObjUnitIso (D.map e).toLRSHom.toShHom

end KLOS.MordellWeil.Jacobian.Bridge.PicLimit
end
