module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Vendor.Weil.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Vendor.Weil.AlgebraicGeometry.EtaleCohomology.SmallEtaleDirectImages
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperDirectImageDirectSums
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoUnbounded
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLocallyConstantLimitCategory

set_option maxSynthPendingDepth 3

/-!
# W4 bridge: `R^q f_*` on the big-site small étale sites is `R^q f_!` for proper `f`

For a proper morphism `f` (compactified by itself, `CompactificationOf.ofProper`), the
higher direct image with proper support of Weil/Stacks (module formalism on Mathlib's small étale
site, transported by `sheafEquiv` and the `ℤ`-module/abelian group equivalence) is isomorphic to
`BigEtaleSite.higherDirectImage`.  Hence constructibility of `R^q f_! F` gives constructibility of
`R^q f_* F`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
attribute [local instance] HasDerivedCategory.standard

universe u

namespace KLOS.Descent.Lnt

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]

/-- `R^q f_!` of a module placed in degree `0`, computed with the identity compactification of the
proper morphism `f`, is `R^q f_*`. -/
def singleProperSupportIso (q : ℕ) :
    DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} ℤ X) 0 ⋙
      higherDirectImageProperSupport f (CompactificationOf.ofProper f) ℤ q ≅
    (etaleModuleDirectImage.{u, 0} ℤ f).rightDerived q :=
  let E := etaleModuleExtensionByZero.{u, 0} ℤ (𝟙 X)
  let e := etaleModuleExtensionByZeroIdIso.{u, 0} ℤ X
  let S1 := DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} ℤ X) 0
  let R := (etaleModuleDirectImage.{u, 0} ℤ f).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} ℤ S) q
  haveI : Limits.PreservesFiniteLimits E := Limits.preservesFiniteLimits_of_natIso e.symm
  haveI : Limits.PreservesFiniteColimits E := Limits.preservesFiniteColimits_of_natIso e.symm
  (Iso.refl _ : S1 ⋙ higherDirectImageProperSupport f (CompactificationOf.ofProper f) ℤ q ≅
      (S1 ⋙ E.rightDerivedFunctorPlus) ⋙ R) ≪≫
    Functor.isoWhiskerRight (singleFunctorCompRightDerivedFunctorPlusIso E) R ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight e S1) R ≪≫
    (Stacks.DerivedIndexing.rightDerivedIso (etaleModuleDirectImage.{u, 0} ℤ f) q).symm

section Big

variable (B : BigEtaleSite.{u})
  [∀ (S T : B.Scheme) (f : T ⟶ S),
    ((smallEtaleBaseChange B f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) AddCommGrpCat.{u + 1}]

/-- The isomorphism between the higher direct image functor of the big étale site (for a proper morphism `f`) and the proper-support higher direct image on the small étale sites, computed via the canonical compactification `CompactificationOf.ofProper f.hom`. -/
def higherDirectImageIsoProperSupport {X S : B.Scheme} (f : X ⟶ S) [IsProper f.hom] (q : ℕ) :
    BigEtaleSite.higherDirectImage.{u + 1} B f q ≅
      smallEtaleHigherDirectImageProperSupport B f.hom (CompactificationOf.ofProper f.hom) q :=
  let EX := SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}
  let ES := SmallEtale.sheafEquiv B S.obj S.property AddCommGrpCat.{u + 1}
  let CX := Sheaf.coefficientEquivalence X.obj.smallEtaleTopology
    AddCommGrpCat.moduleCatIntEquivalence.{u + 1}
  let CS := Sheaf.coefficientEquivalence S.obj.smallEtaleTopology
    AddCommGrpCat.moduleCatIntEquivalence.{u + 1}
  let R := (etaleModuleDirectImage.{u, 0} ℤ f.hom).rightDerived q
  let R' := (etaleAbelianDirectImage.{u, 0} f.hom).rightDerived q
  let a := BigEtaleSite.etaleAbelianHigherDirectImageIso.{u, 0} B f q
  let m := rightDerivedEtaleModuleDirectImageForgetUnivIso.{u, 0} ℤ f.hom q
  let T0 := smallEtaleHigherDirectImageProperSupport B f.hom (CompactificationOf.ofProper f.hom) q
  let e1 : T0 ≅ EX.functor ⋙ CX.functor ⋙ R ⋙ CS.inverse ⋙ ES.inverse :=
    Functor.isoWhiskerLeft (EX.functor ⋙ CX.functor)
      (Functor.isoWhiskerRight (singleProperSupportIso f.hom q) (CS.inverse ⋙ ES.inverse))
  let e2 : EX.functor ⋙ CX.functor ⋙ R ⋙ CS.inverse ⋙ ES.inverse ≅
      EX.functor ⋙ CX.functor ⋙ CX.inverse ⋙ R' ⋙ ES.inverse :=
    Functor.isoWhiskerLeft (EX.functor ⋙ CX.functor) (Functor.isoWhiskerRight m ES.inverse)
  let e3 : EX.functor ⋙ CX.functor ⋙ CX.inverse ⋙ R' ⋙ ES.inverse ≅
      EX.functor ⋙ R' ⋙ ES.inverse :=
    Functor.isoWhiskerLeft EX.functor
      (Functor.isoWhiskerRight CX.unitIso.symm (R' ⋙ ES.inverse))
  let e4 : EX.functor ⋙ R' ⋙ ES.inverse ≅
      EX.functor ⋙ EX.inverse ⋙ BigEtaleSite.higherDirectImage.{u + 1} B f q ⋙ ES.functor ⋙
        ES.inverse :=
    Functor.isoWhiskerLeft EX.functor (Functor.isoWhiskerRight a ES.inverse)
  let e5 : EX.functor ⋙ EX.inverse ⋙ BigEtaleSite.higherDirectImage.{u + 1} B f q ⋙ ES.functor ⋙
        ES.inverse ≅ BigEtaleSite.higherDirectImage.{u + 1} B f q :=
    (Iso.refl _ : EX.functor ⋙ EX.inverse ⋙ BigEtaleSite.higherDirectImage.{u + 1} B f q ⋙
        ES.functor ⋙ ES.inverse ≅ (EX.functor ⋙ EX.inverse) ⋙
          (BigEtaleSite.higherDirectImage.{u + 1} B f q ⋙ ES.functor ⋙ ES.inverse)) ≪≫
      Functor.isoWhiskerRight EX.unitIso.symm
        (BigEtaleSite.higherDirectImage.{u + 1} B f q ⋙ ES.functor ⋙ ES.inverse) ≪≫
      Functor.isoWhiskerLeft (BigEtaleSite.higherDirectImage.{u + 1} B f q) ES.unitIso.symm
  (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5).symm

end Big


section Constructible

variable (B : BigEtaleSite.{u})
  [∀ (S T : B.Scheme) (f : T ⟶ S),
    ((smallEtaleBaseChange B f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) AddCommGrpCat.{u + 1}]

/-- Constructibility of abelian sheaves is invariant under isomorphism. -/
theorem isConstructibleAbelianSheaf_of_iso {X : B.Scheme}
    {F G : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}} (e : F ≅ G)
    (hF : IsConstructibleAbelianSheaf B X F) : IsConstructibleAbelianSheaf B X G := fun U => by
  obtain ⟨s, hs⟩ := hF U
  exact ⟨s, fun i => Stacks.ConstantSheaf.IsFiniteLocallyConstant.of_iso _
    (((smallEtaleBaseChange B (s.inclusion i)).sheafPullback AddCommGrpCat.{u + 1}
      (SmallEtale.topology B X.obj X.property)
      (SmallEtale.topology B (s.piece i).obj (s.piece i).property)).mapIso e) (hs i)⟩

/-- Constructibility of `R^q f_* F` for a proper, finitely presented `f` over a quasi-compact
quasi-separated base and `F` constructible. -/
theorem isConstructibleAbelianSheaf_higherDirectImage_of_isProper {X S : B.Scheme} (f : X ⟶ S)
    [IsProper f.hom] [LocallyOfFinitePresentation f.hom] [CompactSpace S.obj]
    [QuasiSeparatedSpace S.obj]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})
    (hF : IsConstructibleAbelianSheaf B X F) (q : ℕ) :
    IsConstructibleAbelianSheaf B S ((BigEtaleSite.higherDirectImage.{u + 1} B f q).obj F) :=
  isConstructibleAbelianSheaf_of_iso B
    ((higherDirectImageIsoProperSupport B f q).app F).symm
    (isConstructibleAbelianSheaf_smallEtaleHigherDirectImageProperSupport B f.hom
      (CompactificationOf.ofProper f.hom) F hF q)

end Constructible

end KLOS.Descent.Lnt

end
