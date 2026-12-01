module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.Statements
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F2prime
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Vendor.Weil.AlgebraicGeometry.EtaleCohomology.Constructible.TorsionOfConstructible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Vendor.Weil.AlgebraicGeometry.EtaleCohomology.ClopenDecomposition
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Vendor.Weil.AlgebraicGeometry.Sites.EtaleComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.CurveCohomologyTheorem
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CurveConstantCoefficientsUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLocallyConstantIsConstructible
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSiteTorsionDirectImage

set_option maxSynthPendingDepth 3

/-!
# Finiteness of the cohomology of a finite constant sheaf on a curve (W1)

Package W1 of route (B).  Stacks Tag 0A56 (`Stacks.EtaleCohomology.TorsionSheafSituation.
finiteCohomologyOfPrimeToCharacteristic`) already gives finiteness of `H^q(X, F)` for a
constructible torsion sheaf on a separated scheme of finite type and dimension `≤ 1` over an
algebraically closed field, on Mathlib's small étale site.  Here we transport it to the bounded
small étale site `SmallEtale.topology B X` with coefficients in `AddCommGrpCat.{u + 1}`:

* `finite_etaleH_of_isConstructibleAbelianSheaf_of_isSeparated`: the general statement (F1' with
  the extra hypothesis that `f` is separated);
* `finite_etaleH_constantSheaf`: `H^q(X, A_X)` is finite for a finite abelian group `A`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.Neron KLOS.Descent

universe t u

namespace KLOS.Descent.Lnt

section General

variable (B : BigEtaleSite.{u})
  [∀ (S T : B.Scheme) (f : T ⟶ S),
    ((smallEtaleBaseChange B f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) AddCommGrpCat.{u + 1}]

/-- Cohomology of a sheaf on the bounded small étale site with coefficients in
`AddCommGrpCat.{u + 1}` is the cohomology of its transport to Mathlib's small étale site. -/
def cohomologyEquivMathlibSite (X : B.Scheme)
    [HasExt.{t} (Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}) (q : ℕ) :
    Sheaf.H.{t} F q ≃
      Sheaf.H.{u + 1} ((SmallEtale.sheafEquiv B X.obj X.property
        AddCommGrpCat.{u + 1}).functor.obj F) q := by
  letI := SmallEtale.hasExt_sheaf_succ B X.obj X.property
  letI := SmallEtale.enoughInjectives_sheaf_succ B X.obj X.property
  letI : IsGrothendieckAbelian.{u + 1} (Sheaf X.obj.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X.obj
  letI : HasExt.{u + 1} (Sheaf X.obj.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    IsGrothendieckAbelian.hasExt _
  let E := SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}
  exact (Abelian.Ext.chgUniv.{u + 1} : Sheaf.H.{t} F q ≃ Sheaf.H.{u + 1} F q).trans
    ((Stacks.Cohomology.CoefficientLift.sheafHIsoCongr.{u + 1, u + 1}
      (E.unitIso.app F) q).trans
    (Stacks.Cohomology.DenseSubsite.hAddEquiv.{u + 1} (SmallEtale.topology B X.obj X.property)
      X.obj.smallEtaleTopology (SmallEtale.toEtaleSite B X.obj X.property)
      (E.functor.obj F) q).symm).toEquiv

/-- **Finiteness of étale cohomology of constructible sheaves on a separated curve** (Freitag–Kiehl
I.5.3 a), via Stacks Tag 0A56).  This is F1' of `F2prime.lean` with the additional hypothesis that
`f` is separated, which Stacks' theorem requires. -/
theorem finite_etaleH_of_isConstructibleAbelianSheaf_of_isSeparated {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] (X : B.Scheme) (f : X.obj ⟶ Spec (.of k)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (hdim : topologicalKrullDim X.obj ≤ 1)
    [HasExt.{t} (Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})
    (hF : IsConstructibleAbelianSheaf B X F) (q : ℕ) :
    Finite (Sheaf.H.{t} F q) := by
  let E := SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}
  have hT : Stacks.Torsion.torsionSheafProperty X.obj.smallEtaleTopology (E.functor.obj F) :=
    SmallEtale.torsionSheafProperty_sheafEquiv_functor_obj B X F
      (isTorsionSheaf_of_isConstructibleAbelianSheaf B X F hF)
  let S : Stacks.EtaleCohomology.TorsionSheafSituation.{u, 0} :=
    { k := k
      X := X.obj
      structureMorphism := f
      dimension_le_one := hdim
      F := E.functor.obj F
      isTorsion := hT }
  have : IsGrothendieckAbelian.{u + 1} (Sheaf X.obj.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X.obj
  have : HasExt.{u + 1} (Sheaf X.obj.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    IsGrothendieckAbelian.hasExt _
  have hc : Stacks.EtaleCohomology.IsConstructibleEtaleAbelianSheaf.{u, 0} B S.X X.property S.F :=
    ObjectProperty.prop_of_iso (fun G => IsConstructibleAbelianSheaf B X G) (E.unitIso.app F) hF
  have hchar : ringExpChar k = 1 := ringExpChar.eq_one k
  have hfin := (S.finiteCohomologyOfPrimeToCharacteristic.{u + 1, 0, u} B X.property) hc
    (S.isPrimeToCharacteristicTorsion_of_ringExpChar_eq_one hchar) q
  exact Finite.of_equiv _ (cohomologyEquivMathlibSite B X F q).symm

/-- A finite constant sheaf is finite locally constant. -/
theorem isFiniteLocallyConstant_constantSheaf_w1 (X : B.Scheme) (A : AddCommGrpCat.{u + 1})
    [Finite A] :
    Stacks.ConstantSheaf.IsFiniteLocallyConstant (SmallEtale.topology B X.obj X.property)
      ((constantSheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}).obj A) :=
  ⟨fun U => ⟨PUnit, fun _ => U, fun _ => 𝟙 U,
    Stacks.ConstantSheaf.sieve_ofArrows_id_mem (SmallEtale.topology B X.obj X.property) U,
    fun _ => ⟨A, inferInstance, ⟨(Stacks.ConstantSheaf.overPullbackConstantSheafIso
      (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1} U).app A⟩⟩⟩⟩

end General

/-- **W1.** For a finite abelian group `A` and a separated scheme `X` of finite type and
dimension `≤ 1` over an algebraically closed field of characteristic `0` (for instance a smooth
affine curve, possibly disconnected), `H^q(X, A_X)` is finite for all `q`.  The constant sheaf
lives on the bounded small étale site with coefficients in `AddCommGrpCat.{u + 1}`. -/
theorem finite_etaleH_constantSheaf {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (B : BigEtaleSite.{u}) (X : B.Scheme) (f : X.obj ⟶ Spec (.of k)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (hdim : topologicalKrullDim X.obj ≤ 1)
    (A : AddCommGrpCat.{u + 1}) [Finite A]
    [HasExt.{t} (Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})] (q : ℕ) :
    Finite (Sheaf.H.{t}
      ((constantSheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}).obj A) q) := by
  have := SmallEtale.isRightAdjoint_smallEtalePushforward_addCommGrpCat.{u, 0} B
  have := SmallEtale.hasWeakSheafify_over_addCommGrpCat.{u, 0} B
  have := isFiniteLocallyConstant_constantSheaf_w1 B X A
  exact finite_etaleH_of_isConstructibleAbelianSheaf_of_isSeparated B X f hdim _
    (isConstructibleAbelianSheaf_of_isFiniteLocallyConstant B X _) q

/-- **W1** for a smooth affine scheme of dimension `≤ 1` (a possibly disconnected smooth affine
curve). -/
theorem finite_etaleH_constantSheaf_of_smooth_affine {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] (B : BigEtaleSite.{u}) (X : B.Scheme) (f : X.obj ⟶ Spec (.of k))
    [Smooth f] [IsAffine X.obj] (hdim : topologicalKrullDim X.obj ≤ 1)
    (A : AddCommGrpCat.{u + 1}) [Finite A]
    [HasExt.{t} (Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})] (q : ℕ) :
    Finite (Sheaf.H.{t}
      ((constantSheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}).obj A) q) :=
  finite_etaleH_constantSheaf B X f hdim A q

end KLOS.Descent.Lnt

end
