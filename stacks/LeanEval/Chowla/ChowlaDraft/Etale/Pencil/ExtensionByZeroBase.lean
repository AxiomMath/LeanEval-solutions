module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkOfDerivedPushforward
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleUnboundedDerivations
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.MorphismInstances
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangle
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionUnboundedDirectImage
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsion.TorsionCohomologySingle
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.CurveHigherDegreeClasses
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.LowerShriekCompactification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleDerivedSectionsRestriction
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
public import StacksFrontier.CategoryTheory.Sites.Point.UniverseChangeFiber
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryCompQh

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `IsExtensionByZero` and existence of `j_! L`

The characterization `IsExtensionByZero j K L` of `K = j_! L` inside `D(X_ét)`, and the construction of
`j_!` on derived categories of abelian sheaves with `IsExtensionByZero j (j_! L) L`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil

section General

variable {U X : Scheme.{u}}

/-- `K = j_! L` for an open immersion `j : U ⟶ X`: `j⁻¹ K ≅ L` and `K` has vanishing stalks at geometric
points of `X` outside `j(U)`. (This characterizes extension by zero.) -/
structure IsExtensionByZero (j : U ⟶ X) [IsOpenImmersion j] (K : smallEtaleDerivedCategory X)
    (L : smallEtaleDerivedCategory U) : Prop where
  iso : Nonempty ((smallEtaleDerivedPullbackAb j).obj K ≅ L)
  stalk_zero : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (CommRingCat.of Ω) ⟶ X),
    (∀ p, x.base p ∉ Set.range j.base) → Limits.IsZero ((smallEtaleDerivedStalkAb x).obj K)

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- The unit of `j_! ⊣ j^{-1}` as a natural isomorphism `𝟭 ≅ j_! ⋙ j^{-1}`. -/
def extensionByZeroRestrictionIso :
    extensionByZero.{u, 0} j ⋙ smallEtalePullbackAb j ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft _ ((smallEtalePullbackAbIsoInverseImage j) ≪≫
      etaleAbelianInverseImageRestrictionIso.{u, 0} j) ≪≫
    (asIso (extensionByZeroAdj.{u, 0} j).unit).symm

/-- `j_!` on `D(-_ét)`. -/
abbrev derivedExtensionByZeroAb : smallEtaleDerivedCategory U ⥤ smallEtaleDerivedCategory X :=
  (extensionByZero.{u, 0} j).mapDerivedCategory

/-- `j^{-1} j_! ≅ 𝟭` on `D(U_ét)`. -/
def derivedExtensionByZeroRestrictionIso :
    derivedExtensionByZeroAb j ⋙ smallEtaleDerivedPullbackAb j ≅ 𝟭 _ :=
  (Functor.mapDerivedCategoryCompIsoOfIso (extensionByZeroRestrictionIso j)).symm ≪≫
    Stacks.Homology.mapDerivedCategoryIdIso

/-- The stalk of `j_! F` at a geometric point missing `j(U)` is zero. -/
theorem isZero_stalk_extensionByZero {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ X) (hx : ∀ p, x.base p ∉ Set.range j.base)
    (F : Sheaf U.smallEtaleTopology Ab.{u + 1}) :
    Limits.IsZero ((smallEtaleStalkAb x).obj ((extensionByZero.{u, 0} j).obj F)) := by
  have h := isZero_etaleAbelianInverseImage_extensionByZero_of_disjoint.{u, 0} x j
    (Set.disjoint_left.2 fun a ⟨p, hp⟩ ha => hx p (hp ▸ ha)) F
  have e := (etaleAbelianInverseImageSheafFiberIso.{u, 0} x (𝟙 _)).app ((extensionByZero.{u, 0} j).obj F)
  rw [Category.id_comp] at e
  have h2 : Limits.IsZero (((Scheme.pointSmallEtale (𝟙 (Spec (CommRingCat.of Ω)))).ulift.{u + 1}).sheafFiber.obj
      ((etaleAbelianInverseImage.{u, 0} x).obj ((extensionByZero.{u, 0} j).obj F))) :=
    Functor.map_isZero _ h
  exact h2.of_iso (((GrothendieckTopology.Point.sheafFiberUliftNatIso.{_, u + 1} (Scheme.pointSmallEtale x)
    Ab.{u + 1}).symm.app _) ≪≫ e.symm)

/-- An object of a derived category whose cohomology vanishes in every degree is zero
(copied from `StacksFrontier.Algebra.Homology.DerivedCategory.EssentiallyConstant`, where it is private). -/
theorem isZero_of_forall_isZero_homology {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
    (X : DerivedCategory 𝒜)
    (h : ∀ i : ℤ, Limits.IsZero ((DerivedCategory.homologyFunctor 𝒜 i).obj X)) : Limits.IsZero X := by
  have hiso : IsIso (0 : X ⟶ X) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    have h0 : (DerivedCategory.homologyFunctor 𝒜 n).map (0 : X ⟶ X) = 𝟙 _ := by
      rw [Functor.map_zero]
      exact (h n).eq_of_src _ _
    rw [h0]
    infer_instance
  rw [Limits.IsZero.iff_id_eq_zero]
  have h1 := IsIso.hom_inv_id (0 : X ⟶ X)
  rw [Limits.zero_comp] at h1
  exact h1.symm

/-- **`j_! L` satisfies the characterization of extension by zero.** -/
theorem isExtensionByZero_derivedExtensionByZeroAb (L : smallEtaleDerivedCategory U) :
    IsExtensionByZero j ((derivedExtensionByZeroAb j).obj L) L where
  iso := ⟨(derivedExtensionByZeroRestrictionIso j).app L⟩
  stalk_zero x hx := by
    refine isZero_of_forall_isZero_homology _ fun q => ?_
    refine Limits.IsZero.of_iso ?_ (((smallEtaleStalkAb x).mapDerivedCategoryHomologyIso q).app _)
    refine Limits.IsZero.of_iso (isZero_stalk_extensionByZero j x hx _)
      ((smallEtaleStalkAb x).mapIso (((extensionByZero.{u, 0} j).mapDerivedCategoryHomologyIso q).app L).symm).symm

end General

end ChowlaDraft.Pencil

end
