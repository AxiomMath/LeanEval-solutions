module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Vendor.Weil.AlgebraicGeometry.EtaleCohomology.SmallEtaleDirectImages
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Vendor.Weil.Defs.CategoryTheory.Sites.SheafCohomology.Basic
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.SmallEtalePullbackSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldSheaves
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall

set_option maxSynthPendingDepth 3

/-!
# `Hⁿ(X, G) ≅ Γ(Spec k, Rⁿ f_* G)` at an arbitrary coefficient universe

Weil's `higherDirectImageCompGlobalSectionsIso` is stated for coefficients `AddCommGrpCat.{u}`;
its proof is coefficient-universe generic once the corepresentation of sections by `Ext` out of
the constant sheaf is read at the coefficient universe.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry

universe w v u

namespace KLOS.Descent.Lnt.F3

section Generic

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{w}] {T : C} (hT : IsTerminal T)
  [HasExt.{w} (Sheaf J AddCommGrpCat.{w})] [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]

/-- `Ext⁰` out of the constant sheaf `ℤ` is sections over a terminal object. -/
def extZeroIso :
    extFunctorObj.{w} ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ))) 0 ≅
      (sheafSections J AddCommGrpCat.{w}).obj (op T) :=
  NatIso.ofComponents (fun F ↦ (Sheaf.H.equiv₀ F hT).toAddCommGrpIso) (by
    intro F G f
    ext x
    exact (Sheaf.H.equiv₀_naturality hT f x).symm)

/-- `Hⁿ` is `Rⁿ Γ(T, -)` at coefficient universe `w`. -/
def functorHIso (n : ℕ) :
    Sheaf.functorH J n ≅ ((sheafSections J AddCommGrpCat.{w}).obj (op T)).rightDerived n :=
  (ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived_of_extZeroIso
    ((sheafSections J AddCommGrpCat.{w}).obj (op T)) _ (extZeroIso J hT) n).some

end Generic

namespace Big

open BigEtaleSite

variable (B : BigEtaleSite.{u})

/-- Global sections of a direct image are global sections, at coefficient universe `u + 1`. -/
def smallPushforwardCompSectionsIso {X Y : B.Scheme} (f : X ⟶ Y) :
    B.smallPushforward f AddCommGrpCat.{u + 1} ⋙
        (sheafSections (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}).obj
          (op (SmallEtale.final B Y.obj Y.property)) ≅
      (sheafSections (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}).obj
        (op (SmallEtale.final B X.obj X.property)) :=
  (sheafSections _ AddCommGrpCat.{u + 1}).mapIso
    ((smallEtaleBaseChange_finalIsTerminal B f).uniqueUpToIso
      (SmallEtale.finalIsTerminal B X.obj X.property)).symm.op

variable (k : Type u) [Field k] [IsSepClosed k] (hk : B.Contains (Spec (.of k)))

/-- Over a separably closed field, global sections is an equivalence, at coefficients
`AddCommGrpCat.{u + 1}`. -/
theorem isEquivalence_sections_of_isSepClosed :
    ((sheafSections (SmallEtale.topology B (Spec (.of k)) hk) AddCommGrpCat.{u + 1}).obj
      (op (SmallEtale.final B (Spec (.of k)) hk))).IsEquivalence := by
  let E := SmallEtale.sheafEquiv B (Spec (.of k)) hk AddCommGrpCat.{u + 1}
  let T := (SmallEtale.toEtaleSite B (Spec (.of k)) hk).obj (SmallEtale.final B _ hk)
  have : IsIso T.hom := by
    change IsIso (𝟙 _)
    infer_instance
  have hT : IsTerminal T := Stacks.EtaleCohomology.isTerminalOfIsIsoHom T
  have : IsIso (Scheme.Etale.mk (𝟙 (Spec (.of k)))).hom :=
    inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  let e : T ≅ Scheme.Etale.mk (𝟙 (Spec (.of k))) :=
    hT.uniqueUpToIso (Stacks.EtaleCohomology.isTerminalOfIsIsoHom _)
  have := Stacks.EtaleCohomology.isEquivalence_sheafSections_final_of_isSepClosed k
    AddCommGrpCat.{u + 1}
  have : (E.inverse ⋙ (sheafSections (SmallEtale.topology B (Spec (.of k)) hk)
      AddCommGrpCat.{u + 1}).obj (op (SmallEtale.final B (Spec (.of k)) hk))).IsEquivalence :=
    Functor.isEquivalence_of_iso
      ((sheafSections (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u + 1}).mapIso e.op)
  exact Functor.isEquivalence_of_iso
    ((Functor.isoWhiskerRight E.unitIso.symm _ ≪≫ Functor.leftUnitor _).symm ≪≫
      Functor.associator _ _ _).symm

variable {X : B.Scheme} (f : X ⟶ B.obj (Spec (.of k)) hk)
  [HasSheafify (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}]
  [EnoughInjectives (Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})]
  [HasExt.{u + 1} (Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})]

/-- `Γ(Spec k, Rⁱ f_* F) ≅ Hⁱ(X, F)`, at coefficients `AddCommGrpCat.{u + 1}`. -/
def higherDirectImageCompSectionsIso (i : ℕ) :
    higherDirectImage.{u + 1} B f i ⋙
        (sheafSections (SmallEtale.topology B (Spec (.of k)) hk) AddCommGrpCat.{u + 1}).obj
          (op (SmallEtale.final B (Spec (.of k)) hk)) ≅
      Sheaf.functorH (SmallEtale.topology B X.obj X.property) i :=
  haveI := isEquivalence_sections_of_isSepClosed B k hk
  (Functor.rightDerivedCompIso _ _ i).symm ≪≫
    Functor.rightDerivedIsoOfNatIso (smallPushforwardCompSectionsIso B f) i ≪≫
    (functorHIso _ (SmallEtale.finalIsTerminal B X.obj X.property) i).symm

end Big
end KLOS.Descent.Lnt.F3

end
