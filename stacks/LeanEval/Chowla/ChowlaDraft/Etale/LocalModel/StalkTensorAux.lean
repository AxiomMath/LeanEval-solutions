module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.PR2Assembly
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsAbelian
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsPoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProjectionFormulaConstant.SiteCohomology
public import StacksFrontier.CategoryTheory.Sites.Point.UniverseChangeFiber
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkTensorSheafify
public import StacksFrontier.AlgebraicGeometry.Varieties.Kunneth
public import StacksFrontier.CategoryTheory.Sites.Point.ConstantSheafFiber
public import StacksFrontier.CategoryTheory.Sites.ConstantSheaf.PointFiber
public import Mathlib.CategoryTheory.Sites.Point.Map

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Stalks of the small model of the étale site at a geometric point
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.EtaleCoefficients

universe u

namespace ChowlaDraft
namespace PR2

/-- Sheafification of presheaves of commutative rings in universe `u + 1` on the small model
(local, as instance search through the imports otherwise gets stuck on a universe constraint). -/
local instance (priority := high) hasWeakSheafify_topology_commRingCat (X : Scheme.{u}) :
    HasWeakSheafify (topology X) CommRingCat.{u + 1} :=
  sheafToPresheaf_isRightAdjoint _ _

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

/-- The point of the small model of the étale site determined by a geometric point. -/
noncomputable def modelPoint : (topology X).Point.{u + 1} :=
  ((Scheme.pointSmallEtale x).ulift.{u + 1}).map (fromEtale X) (topology X)

/-- The fibre of `modelPoint` on abelian sheaves is the étale stalk. -/
noncomputable def modelPointSheafFiberIso :
    (modelPoint x).sheafFiber (A := AddCommGrpCat.{u + 1}) ≅
      (ProjectionFormulaConstant.siteSheafEquiv X).functor ⋙ smallEtaleStalkAb x :=
  (((Scheme.pointSmallEtale x).ulift.{u + 1}).sheafFiberMapIso (fromEtale X) (topology X)
    AddCommGrpCat.{u + 1}) ≪≫
  Functor.isoWhiskerLeft _ ((Scheme.pointSmallEtale x).sheafFiberUliftNatIso.{u, u + 1} _)


/-- Complexes of modules over a field `R` are K-flat. -/
theorem kFlat_of_isField {R : Type (u + 1)} [CommRing R] (h : IsField R)
    (C : CochainComplex (ModuleCat.{u + 1} R) ℤ) : CochainComplex.KFlat.{u + 1, u + 1} C := by
  letI : Field R := h.toField
  exact CochainComplex.Kunneth.kFlat_of_field.{u + 1} C

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The constant sheaf of rings `Λ̲ = ULift (ℤ/ℓ)` on the small model. -/
noncomputable abbrev coeffO (X : Scheme.{u}) : Sheaf (topology X) CommRingCat.{u + 1} :=
  (EtaleCoefficients.ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O

/-- Sheaves of `Λ̲`-modules on the small model form an abelian category (local, to avoid the
global instance with a free universe). -/
noncomputable local instance (priority := high) abelianCoeffModules (X : Scheme.{u}) :
    Abelian (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (coeffO ℓ X))) :=
  SheafOfModules.instAbelian _

noncomputable local instance (priority := high) abelianCoeffModules' (X : Scheme.{u}) :
    Abelian (SheafOfModules.{u + 1} (Stacks.commRingSheafToRingSheaf.{u + 1, u + 1, u + 1} (coeffO ℓ X))) :=
  abelianCoeffModules ℓ X

/-- The stalk ring of the constant sheaf `Λ̲ = ULift (ℤ/ℓ)` at the point is `Λ`. -/
noncomputable def stalkRingEquiv :
    ULift.{u + 1} (ZMod ℓ) ≃+*
      Stacks.Sheaves.KFlatStalkCriterion.structureStalk.{u + 1} (coeffO ℓ X) (modelPoint x) :=
  by
  have e := CategoryTheory.Sites.constantSheafFiberIso (D := CommRingCat.{u + 1}) (modelPoint x)
    (CommRingCat.of (ULift.{u + 1} (ZMod ℓ)))
  exact e.symm.commRingCatIsoToRingEquiv

/-- The stalk ring of the constant sheaf `Λ̲ = ULift (ℤ/ℓ)` at the point is a field. -/
theorem isField_structureStalk :
    IsField (Stacks.Sheaves.KFlatStalkCriterion.structureStalk.{u + 1}
      (coeffO ℓ X) (modelPoint x)) :=
  (stalkRingEquiv x ℓ).symm.toMulEquiv.isField (Field.toIsField _)

/-- The underlying abelian group of the module stalk is the stalk of the underlying sheaf. -/
noncomputable def moduleFiberForgetIso :
    Stacks.sheafModuleFiberOfCommRing.{u + 1} (modelPoint x) (coeffO ℓ X) ⋙
        forget₂ _ AddCommGrpCat.{u + 1} ≅
      SheafOfModules.toSheaf.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (coeffO ℓ X)) ⋙
        (modelPoint x).sheafFiber :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- The étale stalk of the underlying abelian sheaf of a sheaf of `Λ̲`-modules is the underlying
abelian group of its stalk as a module at `modelPoint x`. -/
noncomputable def etaleToSheafStalkIso :
    etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) X ⋙ smallEtaleStalkAb x ≅
      Stacks.sheafModuleFiberOfCommRing.{u + 1} (modelPoint x) (coeffO ℓ X) ⋙
        forget₂ _ AddCommGrpCat.{u + 1} :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (modelPointSheafFiberIso x).symm ≪≫
    (moduleFiberForgetIso x ℓ).symm

/-- A module is zero iff its underlying abelian group is zero. -/
theorem isZero_forget₂_iff {R : Type (u + 1)} [CommRing R] (Y : ModuleCat.{u + 1} R) :
    IsZero ((forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}).obj Y) ↔ IsZero Y := by
  rw [ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro h
    have : Subsingleton Y := (AddCommGrpCat.isZero_iff_subsingleton.1 h)
    exact this
  · intro h
    exact AddCommGrpCat.isZero_of_subsingleton _

/-- For an exact additive functor `F`, `F` of the `n`-th homology of `M` vanishes iff the complex
`F M` is exact at `n`. -/
theorem isZero_map_homology_iff {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    (F : C ⥤ D) (_ : F.Additive) (_ : PreservesFiniteLimits F) (_ : PreservesFiniteColimits F)
    (M : CochainComplex C ℤ) (n : ℤ) :
    IsZero (F.obj ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).obj M)) ↔
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ⟨fun h => h.of_iso ((M.sc n).mapHomologyIso F),
    fun h => h.of_iso ((M.sc n).mapHomologyIso F).symm⟩

attribute [local instance] HasDerivedCategory.standard

open Stacks.Sheaves.KFlatStalkCriterion in
/-- The étale stalk of the `n`-th cohomology sheaf of a complex of `Λ`-modules vanishes iff the
complex of module stalks at `modelPoint x` is exact at `n`. -/
theorem isZero_stalk_homology_Q_iff
    (M : CochainComplex (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (coeffO ℓ X))) ℤ) (n : ℤ) :
    IsZero ((smallEtaleStalkAb x).obj ((DerivedCategory.homologyFunctor _ n).obj
      ((forgetDerived (ULift.{u + 1} (ZMod ℓ)) X).obj (DerivedCategory.Q.obj M)))) ↔
      (stalkComplex (coeffO ℓ X) (modelPoint x) M).ExactAt n := by
  have hAdd := Stacks.additive_sheafModuleFiberOfCommRing.{u + 1} (modelPoint x) (coeffO ℓ X)
  have hZ : (Stacks.sheafModuleFiberOfCommRing.{u + 1} (modelPoint x)
      (coeffO ℓ X)).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
  have hColim : PreservesFiniteColimits (Stacks.sheafModuleFiberOfCommRing.{u + 1} (modelPoint x)
      (coeffO ℓ X)) := inferInstance
  have hLim : PreservesFiniteLimits (Stacks.sheafModuleFiberOfCommRing.{u + 1} (modelPoint x)
      (coeffO ℓ X)) :=
    Stacks.preservesFiniteLimits_sheafModuleFiberOfCommRing.{u + 1} (modelPoint x) (coeffO ℓ X)
  have e1 := ((etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) X).mapDerivedCategoryHomologyIso n).app
    (DerivedCategory.Q.obj M)
  have e2 := (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (coeffO ℓ X))) n).app M
  refine Iff.trans ?_ (isZero_map_homology_iff
    (Stacks.sheafModuleFiberOfCommRing.{u + 1} (modelPoint x) (coeffO ℓ X)) hAdd hLim hColim M n)
  refine Iff.trans ?_ (isZero_forget₂_iff _)
  let eIso := (smallEtaleStalkAb x).mapIso (e1 ≪≫ (etaleToSheaf (ULift.{u + 1} (ZMod ℓ)) X).mapIso e2) ≪≫
    (etaleToSheafStalkIso x ℓ).app _
  exact ⟨fun h => h.of_iso eIso.symm, fun h => h.of_iso eIso⟩

open Stacks.Sheaves.KFlatStalkCriterion in
/-- If the stalk complex of `L` at `modelPoint x` is acyclic, so is that of the total tensor complex
of `K` and `L` (stalks are fields, so complexes are K-flat, and stalks commute with tensor). -/
theorem acyclic_stalkComplex_tensorComplex
    (K L : CochainComplex (SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (EtaleCoefficients.ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O)) ℤ)
    (h : (stalkComplex (EtaleCoefficients.ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O (modelPoint x) L).Acyclic) :
    (stalkComplex (EtaleCoefficients.ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O (modelPoint x)
      (((Stacks.SheafOfModules.Tensor.tensorComplex
        (EtaleCoefficients.ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O).obj K).obj L)).Acyclic := by
  refine HomologicalComplex.Acyclic.of_iso
    (totalStalkIso (EtaleCoefficients.ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O (modelPoint x)
      (Stacks.SheafOfModules.SitePointStalkSheafify.stalkTensorData.{u + 1} (modelPoint x)
        (EtaleCoefficients.ringedTopos (ULift.{u + 1} (ZMod ℓ)) X).O) K L).symm ?_
  have hK := kFlat_of_isField (isField_structureStalk x ℓ) (stalkComplex (coeffO ℓ X) (modelPoint x) K)
  have h1 := hK _ h
  obtain ⟨s, -⟩ := TotalTensorComplex.cochainComplex_symmetricMonoidalCategory
    (Stacks.Sheaves.KFlatStalkCriterion.structureStalk.{u + 1} (coeffO ℓ X) (modelPoint x) : Type (u + 1))
  have h2 := HomologicalComplex.Acyclic.of_iso
    (s.toBraidedCategory.braiding _ _) h1
  exact h2

end PR2
end ChowlaDraft
