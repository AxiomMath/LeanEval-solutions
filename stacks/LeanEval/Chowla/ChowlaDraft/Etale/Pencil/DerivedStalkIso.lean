module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedGeometricStalkSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SpecializationStalkIdentifications
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkOfDerivedPushforward
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldSheaves
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedUnitComposition

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The derived stalk is derived sections of the inverse image at a geometric point
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil

/-- The canonical comparison `K_x ⟶ RΓ(x, x⁻¹K)` is an isomorphism (Stacks 03Q1, derived). -/
theorem isIso_derivedGeometricStalkToPullbackSections {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    IsIso (derivedGeometricStalkToPullbackSections x) := by
  have h1 : IsIso (geometricStalkToPullbackSectionsAb x) := isIso_geometricStalkToPullbackSectionsAb x
  have : (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{u + 1}).IsEquivalence :=
    isEquivalence_globalSections_of_isSepClosed Ω Ab.{u + 1}
  have : PreservesFiniteColimits (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{u + 1}) := inferInstance
  have : PreservesFiniteLimits (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{u + 1}) := inferInstance
  have := Localization.essSurj DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology Ab.{u + 1}) (.up ℤ))
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro N
  rw [← NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Qh.objObjPreimageIso N)]
  obtain ⟨M⟩ := DerivedCategory.Qh.objPreimage N
  have hfac := derivedGeometricStalkToPullbackSections_fac_app x
    ((HomotopyCategory.quotient _ (.up ℤ)).obj M)
  have hP := Stacks.Homology.DerivedSquare.isIso_totalRightDerivedUnit_app_of_exact
    (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{u + 1})
    (((smallEtalePullbackAb x).mapHomologicalComplex (.up ℤ)).obj M)
  have hτ : IsIso (Stacks.DerivedFunctor.mapHomotopyCategoryOfComp (smallEtaleStalkAb x)
      (smallEtalePullbackAb x) (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{u + 1})
      (geometricStalkToPullbackSectionsAb x)) := by
    unfold Stacks.DerivedFunctor.mapHomotopyCategoryOfComp
    have : ∀ C, IsIso ((NatTrans.mapHomologicalComplex (geometricStalkToPullbackSectionsAb x)
        (.up ℤ)).app C) := fun C => by
      haveI : ∀ n, IsIso (((NatTrans.mapHomologicalComplex (geometricStalkToPullbackSectionsAb x)
        (.up ℤ)).app C).f n) := fun n => by
        simp only [NatTrans.mapHomologicalComplex_app_f]; infer_instance
      exact HomologicalComplex.Hom.isIso_of_components _
    have : IsIso (NatTrans.mapHomotopyCategory (geometricStalkToPullbackSectionsAb x) (.up ℤ)) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun C => by
        first
          | (simp only [NatTrans.mapHomotopyCategory_app]; exact Functor.map_isIso _ _)
          | exact Functor.map_isIso (HomotopyCategory.quotient _ (.up ℤ))
              ((NatTrans.mapHomologicalComplex (geometricStalkToPullbackSectionsAb x)
                (.up ℤ)).app C.as)
    infer_instance
  have hc : IsIso ((smallEtaleStalkAb x).mapDerivedCategoryFactorsh.inv.app
        ((HomotopyCategory.quotient _ (.up ℤ)).obj M) ≫
      (derivedGeometricStalkToPullbackSections x).app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (.up ℤ)).obj M))) := by
    rw [hfac]
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hP inferInstance)
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    (inferInstanceAs (IsIso (((smallEtaleStalkAb x).mapDerivedCategoryFactorsh.app
      ((HomotopyCategory.quotient _ (.up ℤ)).obj M)).inv))) hc

end ChowlaDraft.Pencil
