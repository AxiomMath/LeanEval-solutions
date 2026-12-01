module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
public import StacksFrontier.CategoryTheory.Triangulated.ConnectingMorphismNatTrans
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.Exactness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionUnboundedDirectImage

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Shift compatibility of the descent `exactDerivedDesc` and of `vanishingCyclesFibreMap`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

namespace Stacks.DerivedFunctor

open Pretriangulated in
/-- **Two out of three for a shift-compatible transformation of triangulated functors.** -/
theorem isIso_app_obj₁_of_distTriang {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {Φ Ψ : C ⥤ D} [Φ.CommShift ℤ] [Ψ.CommShift ℤ] [Φ.IsTriangulated] [Ψ.IsTriangulated]
    (τ : Φ ⟶ Ψ) [NatTrans.CommShift τ ℤ] (T : Triangle C) (hT : T ∈ distinguishedTriangles)
    (h₂ : IsIso (τ.app T.obj₂)) (h₃ : IsIso (τ.app T.obj₃)) : IsIso (τ.app T.obj₁) := by
  let φ : Φ.mapTriangle.obj T ⟶ Ψ.mapTriangle.obj T :=
    { hom₁ := τ.app T.obj₁
      hom₂ := τ.app T.obj₂
      hom₃ := τ.app T.obj₃
      comm₁ := τ.naturality T.mor₁
      comm₂ := τ.naturality T.mor₂
      comm₃ :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun z ↦ Φ.map T.mor₃ ≫ z)
              (NatTrans.shift_app_comm τ (1 : ℤ) T.obj₁)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (fun z ↦ z ≫ (Ψ.commShiftIso (1 : ℤ)).hom.app T.obj₁)
                  (τ.naturality T.mor₃)).trans (Category.assoc _ _ _)))) }
  exact isIso₁_of_isIso₂₃ φ (Φ.map_distinguished T hT) (Ψ.map_distinguished T hT) h₂ h₃

section

variable {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] [HasDerivedCategory.{w₁} A₁]
  {A₂ : Type u₂} [Category.{v₂} A₂] [Abelian A₂] [HasDerivedCategory.{w₂} A₂]
  {A₃ : Type u₃} [Category.{v₃} A₃] [Abelian A₃] [HasDerivedCategory.{w₃} A₃]
  (F : A₁ ⥤ A₃) [F.Additive] (G : A₁ ⥤ A₂) [G.Additive] (H : A₂ ⥤ A₃) [H.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (RH : DerivedCategory A₂ ⥤ DerivedCategory A₃)
  (η : H.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RH)
  (τ : F ⟶ G ⋙ H) [RH.CommShift ℤ] [NatTrans.CommShift η ℤ]

/-- The unit of the derived descent transformation commutes with the shift `[1]`. -/
theorem natTransCommShift_exactDerivedDescUnit :
    NatTrans.CommShift (exactDerivedDescUnit F G H RH η τ) ℤ := by
  have := Stacks.Cohomology.BaseChange.natTransCommShift_mapHomotopyCategory τ
  have := Stacks.Cohomology.BaseChange.natTransCommShift_mapHomotopyCategoryCompIso
    (Iso.refl (G ⋙ H))
  dsimp only [exactDerivedDescUnit, mapHomotopyCategoryOfComp]
  infer_instance

/-- The derived descent transformation commutes with the shift `[1]`. -/
theorem natTransCommShift_exactDerivedDesc :
    NatTrans.CommShift (exactDerivedDesc F G H RH η τ) ℤ := by
  have := natTransCommShift_exactDerivedDescUnit F G H RH η τ
  exact Stacks.Triangulated.natTransCommShift_rightDerivedDesc _ _ _ ℤ _ _

end

end Stacks.DerivedFunctor

namespace AlgebraicGeometry

open Stacks.EtaleCohomology AlgebraicGeometry.Scheme

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

section

variable (B : BigEtaleSite.{u}) (X : Scheme.{u}) (hX : B.Contains X) (x : GeometricPoint X)
  {T : Scheme.{u}} (q : T ⟶ strictHenselization B X hX x)
  [((Sheaf.Γ (smallEtaleTopology T) Ab.{u + 1}).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (Sheaf (smallEtaleTopology T) Ab.{u + 1}) (.up ℤ))]

example : (smallEtaleDerivedGlobalSections T).CommShift ℤ := inferInstance

instance : NatTrans.CommShift (smallEtaleDerivedGlobalSectionsUnit T) ℤ := inferInstance

/-- The vanishing-cycles comparison map `vanishingCyclesMap` commutes with the shift `[1]`. -/
theorem natTransCommShift_vanishingCyclesMap :
    NatTrans.CommShift (vanishingCyclesMap B X hX x q) ℤ :=
  Stacks.DerivedFunctor.natTransCommShift_exactDerivedDesc _ _ _ _ _ _

/-- The derived global-sections functor `RΓ(T, -)` on the small étale site is triangulated. -/
theorem isTriangulated_smallEtaleDerivedGlobalSections :
    (smallEtaleDerivedGlobalSections T).IsTriangulated :=
  Stacks.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor
    Stacks.DerivedFunctor.exists_quasiIso_isKInjective _ (smallEtaleDerivedGlobalSections T)
    (smallEtaleDerivedGlobalSectionsUnit T)

open Pretriangulated in
/-- Two out of three for `α_{K,x,t}` along a distinguished triangle of `D(X_ét)`. -/
theorem isIso_vanishingCyclesMap_app_obj₁_of_distTriang
    (T' : Triangle (smallEtaleDerivedCategory X)) (hT : T' ∈ distinguishedTriangles)
    (h₂ : IsIso ((vanishingCyclesMap B X hX x q).app T'.obj₂))
    (h₃ : IsIso ((vanishingCyclesMap B X hX x q).app T'.obj₃)) :
    IsIso ((vanishingCyclesMap B X hX x q).app T'.obj₁) := by
  have := natTransCommShift_vanishingCyclesMap B X hX x q
  have := isTriangulated_smallEtaleDerivedGlobalSections (T := T)
  exact Stacks.DerivedFunctor.isIso_app_obj₁_of_distTriang
    (Φ := smallEtaleDerivedStalkAb x.hom)
    (Ψ := smallEtaleDerivedPullbackAb (q ≫ strictHenselizationToBase B X hX x) ⋙
        smallEtaleDerivedGlobalSections T)
    (vanishingCyclesMap B X hX x q) T' hT h₂ h₃

end

end AlgebraicGeometry
