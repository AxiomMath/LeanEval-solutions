module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.RootsOfUnityCurvesFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleCoefficientLift
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.DenseSubsiteCohomology

set_option maxSynthPendingDepth 3

/-!
# R2-DIM, bridge: cohomology of `ℤ/n` on Mathlib's small étale site (coefficients `AddCommGrpCat.{1}`)
versus the bounded site of Stacks 021B (coefficients `AddCommGrpCat.{0}`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace RamanujanPetersson

variable (B : BigEtaleSite.{0}) (Z : Scheme.{0}) (hZ : B.Contains Z) (n : ℕ)

set_option linter.unusedVariables false in
/-- Step 1: bounded site `.{0}` to Mathlib site `.{0}`. -/
def boundedToMathlibAddEquiv
    [HasExt.{0} (Sheaf (SmallEtale.topology B Z hZ) AddCommGrpCat.{0})]
    [HasExt.{0} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{0})] (q : ℕ) :
    Sheaf.H.{0} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift.{0} (ZMod n)))) q ≃+
      Sheaf.H.{0} (smallEtaleConstantZModSheaf B Z hZ n) q := by
  haveI : HasSheafify Z.smallEtaleTopology AddCommGrpCat.{0} :=
    etaleSheaves_hasSheafify_of_univLE.{0, 0} Z
  haveI : (( SmallEtale.toEtaleSite B Z hZ).sheafPushforwardContinuous AddCommGrpCat.{0}
      (SmallEtale.topology B Z hZ) Z.smallEtaleTopology).IsEquivalence :=
    (SmallEtale.sheafEquiv B Z hZ AddCommGrpCat.{0}).symm.isEquivalence_functor
  refine (Stacks.Cohomology.DenseSubsite.hAddEquiv (SmallEtale.topology B Z hZ)
    Z.smallEtaleTopology (SmallEtale.toEtaleSite B Z hZ) _ q).trans ?_
  exact Stacks.Cohomology.CoefficientLift.sheafHIsoCongr.{0, 0}
    ((Stacks.Cohomology.DenseSubsite.constantSheafRestrictionIso (SmallEtale.topology B Z hZ)
      Z.smallEtaleTopology (SmallEtale.toEtaleSite B Z hZ)).app _) q

section Lift

open Stacks.Cohomology.CoefficientLift

local instance (Z : Scheme.{0}) : HasSheafify Z.smallEtaleTopology AddCommGrpCat.{0} :=
  etaleSheaves_hasSheafify_of_univLE.{0, 0} Z

local instance (Z : Scheme.{0}) : HasSheafify Z.smallEtaleTopology AddCommGrpCat.{1} :=
  etaleSheaves_hasSheafify_of_univLE.{0, 1} Z

local instance (Z : Scheme.{0}) :
    Z.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{1, 0} :=
  (etaleUlift_properties.{0, 0, 1} Z).1

local instance (Z : Scheme.{0}) :
    (sheafCompose Z.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1, 0}).PreservesInjectiveObjects :=
  (etaleUlift_properties.{0, 0, 1} Z).2

/-- The constant sheaf `ULift ℤ/n` at coefficients `.{1}` is the lift of the one at `.{0}`. -/
def constantZModUliftIso (Z : Scheme.{0}) (n : ℕ) :
    (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n))) ≅
      (sheafCompose Z.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1, 0}).obj
        ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (ULift.{0} (ZMod n)))) := by
  let e : AddCommGrpCat.of (ULift.{1} (ZMod n)) ≅
      AddCommGrpCat.uliftFunctor.{1, 0}.obj (AddCommGrpCat.of (ULift.{0} (ZMod n))) :=
    AddEquiv.toAddCommGrpIso
      { toFun := fun x => ⟨⟨x.down⟩⟩
        invFun := fun x => ⟨x.down.down⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  exact (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).mapIso e ≪≫
    (sheafComposeNatIso Z.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1, 0}
      (sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{0})
      (sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{1})).app
      ((Functor.const Z.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} (ZMod n))))

end Lift

/-- **The bridge**: cohomology of the constant sheaf `ℤ/n` on Mathlib's small étale site (at
coefficients `.{1}`, `Ext` universe `1`) is that of the bounded site of Stacks 021B. -/
def mathlibToBoundedAddEquiv [HasExt.{1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{1})] (q : ℕ) :
    haveI : HasExt.{0} (Sheaf (SmallEtale.topology B Z hZ) AddCommGrpCat.{0}) :=
      IsGrothendieckAbelian.hasExt _
    Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n)))) q ≃+
      Sheaf.H.{0} (smallEtaleConstantZModSheaf B Z hZ n) q :=
  haveI : HasExt.{0} (Sheaf (SmallEtale.topology B Z hZ) AddCommGrpCat.{0}) :=
    IsGrothendieckAbelian.hasExt _
  haveI : IsGrothendieckAbelian.{0} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{0}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Z AddCommGrpCat.{0}
  haveI : HasExt.{0} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{0}) :=
    IsGrothendieckAbelian.hasExt _
  haveI : HasSheafify Z.smallEtaleTopology AddCommGrpCat.{1} :=
    etaleSheaves_hasSheafify_of_univLE.{0, 1} Z
  haveI : Z.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{1, 0} :=
    (etaleUlift_properties.{0, 0, 1} Z).1
  (Stacks.Cohomology.CoefficientLift.sheafHIsoCongr.{1, 1} (constantZModUliftIso Z n) q).trans
    ((smallEtaleSheafHUliftAddEquiv Z _ q).symm.trans (boundedToMathlibAddEquiv B Z hZ n q))

end RamanujanPetersson
