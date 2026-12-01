module

public import StacksFrontier.AlgebraicGeometry.Perfect.FibreBettiNumbersCohomologyBaseChange
public import StacksFrontier.AlgebraicGeometry.AffineHigherDirectImage.SecondLegCollapse
public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula
public import StacksFrontier.AlgebraicGeometry.Cohomology.DerivedPushforwardAffineBaseHomology

set_option maxSynthPendingDepth 3

/-!
# L2, step 4a: a flat proper family with vanishing higher direct images has vanishing base changes

If `Rⁱf_*F = 0` for all `i : ℤ` then `Rf_*F = 0` in `D(S)`, and for any cartesian square the
derived base change `Rf'_*(g')^*F ≅ Lg^*Rf_*F = 0`  (Tag 0B91 / 08IB).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)

universe u

namespace KLOS.AV.L2

attribute [local instance 10000] HasDerivedCategory.standard

theorem isZero_of_forall_isZero_homology {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (X : DerivedCategory C)
    (h : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor C i).obj X)) : IsZero X := by
  have hiso : IsIso (0 : X ⟶ X) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    have h0 : (DerivedCategory.homologyFunctor C n).map (0 : X ⟶ X) = 𝟙 _ := by
      rw [Functor.map_zero]
      exact (h n).eq_of_src _ _
    rw [h0]
    infer_instance
  rw [IsZero.iff_id_eq_zero]
  have h1 := IsIso.hom_inv_id (0 : X ⟶ X)
  rw [zero_comp] at h1
  exact h1.symm

theorem isZero_totalDirectImage_of_isZero_higher {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (h : ∀ i : ℤ, IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus i).obj F)) :
    IsZero (FibreBetti.totalDirectImage f F) := by
  refine isZero_of_forall_isZero_homology _ fun i => ?_
  obtain ⟨e⟩ := Stacks.AffineHigherDirectImage.nonempty_homologyFunctor_derivedPushforward_iso f F i
  exact (h i).of_iso e

theorem isZero_totalDirectImage_pullback {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {f' : X' ⟶ S'} {g' : X' ⟶ X} (hsq : IsPullback g' f' f g) {F : X.Modules}
    (hfam : FibreBetti.IsFlatFamily f F)
    (h : IsZero (FibreBetti.totalDirectImage f F)) :
    IsZero (FibreBetti.totalDirectImage f' ((Scheme.Modules.pullback g').obj F)) := by
  obtain ⟨e⟩ := ProperFlatDirectImage.nonempty_derivedPullback_derivedPushforwardModule_iso f
    hfam.finitePresentation F hfam.isFinitePresentation hfam.isFlatOver g f' g' hsq
  have h' : IsZero ((derivedPullback g.toLRSHom.toShHom).obj
      (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule f F)) :=
    Functor.map_isZero _ h
  exact h'.of_iso e.symm

theorem subsingleton_cohomologyK_of_isZero_totalDirectImage {k : Type u} [Field k]
    {X' : Scheme.{u}} (f' : X' ⟶ Spec (.of k)) [QuasiCompact f'] [QuasiSeparated f']
    (G : X'.Modules) [G.IsQuasicoherent]
    (h : IsZero (FibreBetti.totalDirectImage f' G)) (n : ℕ) :
    Subsingleton (Stacks.CechKunneth.cohomologyK f' G n) := by
  obtain ⟨e⟩ := Stacks.AffineHigherDirectImage.nonempty_homologyFunctor_derivedPushforward_iso f' G n
  have h1 : IsZero (((Scheme.Modules.pushforward f').rightDerivedPlus (n : ℤ)).obj G) :=
    (Functor.map_isZero _ h).of_iso e.symm
  have h2 : IsZero (((Scheme.Modules.pushforward f').rightDerived n).obj G) :=
    (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff _ n G).2 h1
  have h3 := (Stacks.Cohomology.AffineBase.sectionsRightDerivedPushforwardIso f' n).app
    (⟨G, inferInstance⟩ : (SheafOfModules.isQuasicoherent X'.ringCatSheaf).FullSubcategory)
  have h4 : IsZero (((Stacks.Cohomology.sectionsFunctor (Spec (CommRingCat.of k)) ⊤).obj
      (((Scheme.Modules.pushforward f').rightDerived n).obj G))) := Functor.map_isZero _ h2
  have h5 := h4.of_iso h3
  have := ModuleCat.subsingleton_of_isZero h5
  exact ⟨fun a b => this.elim a b⟩

end KLOS.AV.L2

end
