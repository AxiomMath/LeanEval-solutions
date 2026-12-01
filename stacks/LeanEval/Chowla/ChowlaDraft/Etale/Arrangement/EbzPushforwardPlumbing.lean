module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Basic
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.LocalCoordinates
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.DenseOpenSmoothDuality

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenImmersionBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GlobalLefschetzNumberOfCtf
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoIndependence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenImmersionDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveHigherVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StrictHenselizationStalkReduction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.StalkwiseCriterion
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SupportedSheaves
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SmoothLimitBaseChange
public import LeanEval.Chowla.ChowlaDraft.Etale.SmoothBaseChangeAb
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ExtensionByZeroOplaxMonoidal
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PointClassNonzeroTransport
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerLocalVanishing
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.StalkVanishing
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.UnitSquares
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.BiprodCancel
public import LeanEval.Chowla.ChowlaDraft.Etale.ModuleTrace
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.IrreducibleU
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.KummerDoubleCoverEtale
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ProdKummerReduction
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.KummerSquareIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoUnbounded
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.PushforwardCompAcyclic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Step 1 and 2 of concentration: `j_! L ≅ Rj_* L` on a general-position arrangement complement

See `Concentration.lean` for the overall plan.  `Hc_iso_H` is deduced from the general
`Hc_iso_H_of_isZero_boundary` (open-closed triangle 0GKL/0GKP applied to `K = Rj_* L`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft


attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

open Stacks.DerivedFunctor in
/-- `j^{-1} Rj_* N ≅ N` for an open immersion `j` (base change along `j` of `j` itself). -/
noncomputable def restrictionDerivedDirectImageIso {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (Λ : Type) [Ring Λ]
    (N : DerivedCategory.Plus (EtaleModules.{u, 0} Λ U)) :
    (etaleModuleRestriction.{u, 0} Λ j).mapDerivedCategoryPlus.obj
        ((etaleModuleDerivedDirectImage.{u, 0} Λ j).obj N) ≅ N := by
  have sq : IsPullback (𝟙 U) (𝟙 U) j j := IsKernelPair.id_of_mono j
  haveI := isIso_etaleModuleDerivedBaseChange_of_isOpenImmersion.{u, 0} Λ j sq N
  exact
    ((Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso (etaleModuleInverseImageRestrictionIso.{u, 0} Λ j)).symm.app
        _) ≪≫
      asIso ((etaleModuleDerivedBaseChange.{u, 0} Λ j (𝟙 U) j (𝟙 U) sq.w.symm).app N) ≪≫
      (etaleModuleDerivedDirectImage.{u, 0} Λ (𝟙 U)).mapIso
        ((etaleModuleDerivedInverseImagePlusIdIso Λ U).app N) ≪≫
      (asIso ((etaleModuleDerivedDirectImageIdUnit Λ U).app N)).symm

open Stacks.DerivedFunctor CategoryTheory.Pretriangulated in
attribute [local instance] Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus in
/-- `j_! j^* M ≅ M` when `i^* M = 0`, for the open-closed decomposition `(j, i)` (Stacks 0GKL). -/
theorem nonempty_extensionByZeroRestrictionIsoOfIsZero {U Z X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i]
    (hij : Set.range j.base = (Set.range i.base)ᶜ) (Λ : Type) [Ring Λ]
    (M : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    (h0 : IsZero ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj M)) :
    Nonempty ((etaleModuleDerivedExtensionByZero.{u, 0} Λ j).obj
        ((etaleModuleRestriction.{u, 0} Λ j).mapDerivedCategoryPlus.obj M) ≅ M) := by
  obtain ⟨δ, hδ⟩ := exists_distTriang_etaleModuleExtensionByZero_directImage Λ i j
    hij (DerivedCategory.Plus.ι.obj M)
  obtain ⟨a₀, b₀, c₀, h₀⟩ := DerivedCategory.Plus.exists_distinguished_of_ι_objIso _ hδ
    ((etaleModuleDerivedExtensionByZero.{u, 0} Λ j).obj
      ((etaleModuleRestriction.{u, 0} Λ j).mapDerivedCategoryPlus.obj M)) M
    ((etaleModuleDerivedDirectImage.{u, 0} Λ i).obj
      ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj M))
    (DerivedCategory.Plus.ι.mapIso
        ((exactMapDerivedCategoryPlusIso (etaleModuleExtensionByZero.{u, 0} Λ j)).symm.app
          ((etaleModuleRestriction.{u, 0} Λ j).mapDerivedCategoryPlus.obj M)) ≪≫
      (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm.app
        (DerivedCategory.Plus.ι.obj M))
    (Iso.refl _)
    (DerivedCategory.Plus.ι.mapIso
        ((exactMapDerivedCategoryPlusIso (etaleModuleDirectImage.{u, 0} Λ i)).symm.app
          ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj M)) ≪≫
      (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm.app
        (DerivedCategory.Plus.ι.obj M))
  have hz : IsZero ((etaleModuleDerivedDirectImage.{u, 0} Λ i).obj
      ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj M)) :=
    Functor.map_isZero _ h0
  haveI : IsIso a₀ := (Triangle.isZero₃_iff_isIso₁ _ h₀).1 hz
  exact ⟨asIso a₀⟩

open Stacks.DerivedFunctor in
/-- `j_! N ≅ Rj_* N` for an open immersion `j` whose complementary closed immersion `i` satisfies
`i^* Rj_* N = 0` (Stacks 0GKL applied to `M = Rj_* N`, and `j^* Rj_* N ≅ N`). -/
theorem nonempty_extensionByZero_iso_directImage_of_isZero {U Z X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i]
    (hij : Set.range j.base = (Set.range i.base)ᶜ) (Λ : Type) [Ring Λ]
    (N : DerivedCategory.Plus (EtaleModules.{u, 0} Λ U))
    (h0 : IsZero ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} Λ j).obj N))) :
    Nonempty ((etaleModuleDerivedExtensionByZero.{u, 0} Λ j).obj N ≅
      (etaleModuleDerivedDirectImage.{u, 0} Λ j).obj N) := by
  obtain ⟨e1⟩ := nonempty_extensionByZeroRestrictionIsoOfIsZero j i hij Λ _ h0
  exact ⟨(etaleModuleDerivedExtensionByZero.{u, 0} Λ j).mapIso
    (restrictionDerivedDirectImageIso j Λ N).symm ≪≫ e1⟩

open Stacks.EtaleCohomology in
/-- The inverse image `i^* H` of a sheaf of modules vanishes if the stalks of the underlying
abelian sheaf of `H` vanish at all geometric points of `X` factoring through `i`. -/
theorem isZero_etaleModuleInverseImage_of_stalks {Z X : Scheme.{u}} (i : Z ⟶ X) (Λ : Type)
    [Ring Λ] (H : EtaleModules.{u, 0} Λ X)
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ Z),
      IsZero ((smallEtaleStalkAb (w ≫ i)).obj ((etaleModuleForgetAb.{u, 0} Λ X).obj H))) :
    IsZero ((etaleModuleInverseImage.{u, 0} Λ i).obj H) := by
  set A := (etaleModuleForgetAb.{u, 0} Λ Z).obj ((etaleModuleInverseImage.{u, 0} Λ i).obj H)
    with hA
  have e₁ : etaleAbelianInverseImage.{u, 0} i ≅ smallEtalePullbackAb i :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (smallEtaleBaseChange i)
        AddCommGrpCat.{u + 1} X.smallEtaleTopology Z.smallEtaleTopology).leftAdjointUniq
      ((smallEtaleBaseChange i).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
        X.smallEtaleTopology Z.smallEtaleTopology)
  have hz : ∀ x : GeometricPoint Z, IsZero ((smallEtaleStalkAb x.hom).obj A) := by
    intro x
    refine (h x.hom).of_iso ?_
    exact (smallEtaleStalkAb x.hom).mapIso
      ((etaleModuleForgetInverseImageIso.{u, 0} Λ i).app H).symm ≪≫
      (smallEtaleStalkAb x.hom).mapIso (e₁.app _) ≪≫ (smallEtalePullbackStalkAbIso i x.hom).app _
  have hiso : IsIso (0 : A ⟶ A) := by
    rw [isIso_iff_forall_isIso_smallEtaleStalkAb]
    intro x
    rw [Functor.map_zero]
    exact (hz x).isIso (hz x) _
  have hA0 : IsZero A := by
    rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : A ⟶ A), comp_zero]
  rw [IsZero.iff_id_eq_zero]
  exact (etaleModuleForgetAb.{u, 0} Λ Z).map_injective (by simpa using hA0.eq_of_src _ _)

open Stacks.EtaleCohomology Stacks.DerivedFunctor in
/-- **Stalk criterion for `i^* Rj_* N = 0`.**  Let `N` be a sheaf of `Λ`-modules on `U`, `j : U ⟶ X`
and `i : Z ⟶ X`.  If the stalks of all `R^q j_*` of the underlying abelian sheaf of `N` vanish at
all geometric points of `X` factoring through `i`, then `i^* Rj_* (N[0]) = 0` in `D⁺(Z, Λ)`. -/
theorem isZero_inverseImage_derivedDirectImage_single_of_stalks {U Z X : Scheme.{u}}
    (j : U ⟶ X) (i : Z ⟶ X) (Λ : Type) [Ring Λ] (N : EtaleModules.{u, 0} Λ U)
    (h : ∀ (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ Z),
      IsZero ((smallEtaleStalkAb (w ≫ i)).obj
        (((smallEtalePushforwardAb j).rightDerived q).obj
          ((etaleModuleForgetAb.{u, 0} Λ U).obj N)))) :
    IsZero ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} Λ j).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj N))) := by
  set M := (etaleModuleDerivedDirectImage.{u, 0} Λ j).obj
    ((DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} Λ U) 0).obj N) with hM
  refine isZero_of_forall_isZero_homology_plus _ fun n => ?_
  refine IsZero.of_iso ?_ (etaleModuleDerivedInverseImagePlusHomologyIso Λ i M n)
  refine isZero_etaleModuleInverseImage_of_stalks i Λ _ fun {Ω} _ _ w => ?_
  have hGE : M.IsGE 0 := Functor.isGE_rightDerivedFunctorPlus_obj _ _ 0
  rcases lt_or_ge n 0 with hn | hn
  · have h0 := DerivedCategory.Plus.isZero_homology_of_isGE' M 0 n hn
    exact Functor.map_isZero _ (Functor.map_isZero _ h0)
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine (h q w).of_iso ?_
    refine (smallEtaleStalkAb (w ≫ i)).mapIso ?_
    refine ((etaleModuleForgetAb.{u, 0} Λ X).mapIso
      ((DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).mapIso (Iso.refl M)).symm ≪≫ ?_)
    refine (etaleModuleForgetAb.{u, 0} Λ X).mapIso
      ((Stacks.DerivedIndexing.rightDerivedIso (etaleModuleDirectImage.{u, 0} Λ j) q).app N).symm
      ≪≫ ?_
    exact etaleModuleForgetRightDerivedDirectImageIso Λ j N q

section ProjectionFormula

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal in
attribute [local instance] Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  moduleCat_hasLimitsOfSize isMonoidal_W_etaleModules in
/-- **Projection formula for `j_!` of an open immersion** (non-derived, sheaves of `Λ`-modules):
`j_!(j^* F ⊗ N) ≅ F ⊗ j_! N`.  The comparison map is adjoint to
`j^* F ⊗ N → j^* F ⊗ j^* j_! N → j^*(F ⊗ j_! N)`; it is an isomorphism after `j^*` (the unit of
`j_! ⊣ j^*` is invertible) and after the inverse image to the closed complement (both sides
vanish). -/
theorem nonempty_extensionByZero_tensor_restriction_iso {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (Λ : Type) [CommRing Λ] (F : EtaleModules.{u, 0} Λ X)
    (N : EtaleModules.{u, 0} Λ U) :
    Nonempty ((etaleModuleExtensionByZero.{u, 0} Λ j).obj
        (((etaleModuleTensor.{u, 0} Λ U).obj ((etaleModuleRestriction.{u, 0} Λ j).obj F)).obj N) ≅
      ((etaleModuleTensor.{u, 0} Λ X).obj F).obj
        ((etaleModuleExtensionByZero.{u, 0} Λ j).obj N)) := by
  let L := etaleModuleExtensionByZero.{u, 0} Λ j
  let J := etaleModuleInverseImage.{u, 0} Λ j
  let adj := etaleModuleExtensionByZeroInverseImageAdj Λ j
  let Zc : TopologicalSpace.Closeds X :=
    ⟨(Set.range j.base)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let i := (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι
  have hij : Set.range j.base = (Set.range i.base)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
    exact (compl_compl _).symm
  let I := etaleModuleInverseImage.{u, 0} Λ i
  let φ : L.obj (J.obj F ⊗ N) ⟶ F ⊗ L.obj N :=
    (adj.homEquiv _ _).symm (J.obj F ◁ adj.unit.app N ≫ Functor.LaxMonoidal.μ J F (L.obj N))
  haveI : IsIso (J.map φ) := by
    have h : J.map φ = inv (adj.unit.app (J.obj F ⊗ N)) ≫
        (J.obj F ◁ adj.unit.app N ≫ Functor.LaxMonoidal.μ J F (L.obj N)) := by
      rw [IsIso.eq_inv_comp]
      exact (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply (adj.homEquiv _ _) _)
    rw [h]
    infer_instance
  have h₁ : IsZero (I.obj (L.obj (J.obj F ⊗ N))) :=
    isZero_etaleModuleInverseImage_extensionByZero Λ i j hij _
  have h₂ : IsZero (I.obj (F ⊗ L.obj N)) :=
    ((tensorLeft (I.obj F)).map_isZero
      (isZero_etaleModuleInverseImage_extensionByZero Λ i j hij N)).of_iso
      (Functor.Monoidal.μIso I F (L.obj N)).symm
  haveI : IsIso (I.map φ) := ⟨⟨h₂.to_ _, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩
  haveI : IsIso φ := isIso_of_isIso_etaleModuleInverseImage Λ i j hij _
  exact ⟨L.mapIso (whiskerRightIso ((etaleModuleInverseImageRestrictionIso.{u, 0} Λ j).app F).symm N)
    ≪≫ asIso φ⟩

end ProjectionFormula

section Step1Assembly

open MonoidalCategory in
attribute [local instance] Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  moduleCat_hasLimitsOfSize isMonoidal_W_etaleModules in
/-- **Step 1 assembly (abstract form).**  Let `V → B` (`pr2`) and the open immersion `j1 : G → B`,
`jU : U → V` its base change (`pr2U : U → G`), `pr1 : V → W`.  If `N ≅ (jU ≫ pr1)^* A ⊗ pr2U^* L`
on `U` and `i^* Rj_* N = 0` on the closed complement `i` of `jU`, then
`Rj_* N ≅ pr1^* A ⊗ pr2^* (j1_! L)` (as objects of `D⁺(V)`, the right side placed in degree 0).
Proof: `Rj_* N ≅ Rj_! N` (Stacks 0GKL), `j_!` is exact, the projection formula, and base change
of `j_!` along `pr2`. -/
theorem nonempty_directImage_single_iso_tensor {U V W G B Z : Scheme.{u}}
    (jU : U ⟶ V) [IsOpenImmersion jU] (j1 : G ⟶ B) [IsOpenImmersion j1]
    (pr2 : V ⟶ B) (pr2U : U ⟶ G) (sq : IsPullback pr2U jU j1 pr2) (pr1 : V ⟶ W)
    (i : Z ⟶ V) [IsClosedImmersion i] (hij : Set.range jU.base = (Set.range i.base)ᶜ)
    (Λ : Type) [CommRing Λ] (A : EtaleModules.{u, 0} Λ W) (L : EtaleModules.{u, 0} Λ G)
    (N : EtaleModules.{u, 0} Λ U)
    (e : N ≅ ((etaleModuleTensor.{u, 0} Λ U).obj
      ((etaleModuleInverseImage.{u, 0} Λ (jU ≫ pr1)).obj A)).obj
        ((etaleModuleInverseImage.{u, 0} Λ pr2U).obj L))
    (h0 : IsZero ((etaleModuleInverseImage.{u, 0} Λ i).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} Λ jU).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj N)))) :
    Nonempty ((etaleModuleDerivedDirectImage.{u, 0} Λ jU).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj N) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj
        (((etaleModuleTensor.{u, 0} Λ V).obj ((etaleModuleInverseImage.{u, 0} Λ pr1).obj A)).obj
          ((etaleModuleInverseImage.{u, 0} Λ pr2).obj
            ((etaleModuleExtensionByZero.{u, 0} Λ j1).obj L)))) := by
  obtain ⟨e1⟩ := nonempty_extensionByZero_iso_directImage_of_isZero jU i hij Λ _ h0
  obtain ⟨e2⟩ := nonempty_extensionByZero_tensor_restriction_iso jU Λ
    ((etaleModuleInverseImage.{u, 0} Λ pr1).obj A) ((etaleModuleInverseImage.{u, 0} Λ pr2U).obj L)
  let e3 : (etaleModuleExtensionByZero.{u, 0} Λ jU).obj N ≅
      ((etaleModuleTensor.{u, 0} Λ V).obj ((etaleModuleInverseImage.{u, 0} Λ pr1).obj A)).obj
        ((etaleModuleExtensionByZero.{u, 0} Λ jU).obj
          ((etaleModuleInverseImage.{u, 0} Λ pr2U).obj L)) := by
    refine (etaleModuleExtensionByZero.{u, 0} Λ jU).mapIso (e ≪≫ ?_) ≪≫ e2
    exact ((etaleModuleTensor.{u, 0} Λ U).mapIso
      (((etaleModuleInverseImageCompIso.{u, 0} Λ jU pr1).app A) ≪≫
        ((etaleModuleInverseImageRestrictionIso.{u, 0} Λ jU).app _))).app _
  let e4 : (etaleModuleExtensionByZero.{u, 0} Λ jU).obj
      ((etaleModuleInverseImage.{u, 0} Λ pr2U).obj L) ≅
      (etaleModuleInverseImage.{u, 0} Λ pr2).obj ((etaleModuleExtensionByZero.{u, 0} Λ j1).obj L) :=
    (etaleModuleInverseImageExtensionByZeroIso.{u, 0} Λ sq).app L
  let e5 := ((etaleModuleTensor.{u, 0} Λ V).obj
      ((etaleModuleInverseImage.{u, 0} Λ pr1).obj A)).mapIso e4
  let e6 := (singleFunctorCompRightDerivedFunctorPlusIso
    (etaleModuleExtensionByZero.{u, 0} Λ jU)).app N
  exact ⟨e1.symm ≪≫ e6 ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso (e3 ≪≫ e5)⟩

end Step1Assembly

/-- **Step 2, general form.**  Let `jc` be a compactification of a separated finite type
`k`-scheme `X` and `K ∈ D⁺(X)`.  If `i^* Rj_* K = 0` on the complement `Z` of `X` in the
compactification, then `H^n_c(X, K) ≅ H^n(X, K)`.  Proof: apply `Rf̄_* ∘ -` to the triangle
`j_! j^* M → M → i_* i^* M` (Stacks 0GKL) for `M = Rj_* K`, using `j^* Rj_* K ≅ K`. -/
theorem Hc_iso_H_of_isZero_boundary (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (ℓ : ℕ) [Fact ℓ.Prime] (jc : CompactificationOf (Over.mk f))
    (K : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod ℓ) X))
    {Z : Scheme.{u}} (z : Z ⟶ jc.space) [IsClosedImmersion z]
    (hz : Set.range z.base = (Set.range jc.immersion.base)ᶜ)
    (h0 : IsZero ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) z).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} (ZMod ℓ) jc.immersion).obj K))) (n : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup.{u, 0} k f jc (ZMod ℓ) n).obj K ≅
      (DerivedCategory.Plus.homologyFunctor _ n).obj
        ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) X).obj K)) := by
  have hij : Set.range jc.immersion.base = (Set.range z.base)ᶜ := by rw [hz, compl_compl]
  obtain ⟨e1⟩ := nonempty_extensionByZeroRestrictionIsoOfIsZero jc.immersion z hij (ZMod ℓ) _ h0
  let M := (etaleModuleDerivedDirectImage.{u, 0} (ZMod ℓ) jc.immersion).obj K
  have e2 : (etaleModuleDerivedExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj K ≅ M :=
    (etaleModuleDerivedExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).mapIso
      (restrictionDerivedDirectImageIso jc.immersion (ZMod ℓ) K).symm ≪≫ e1
  refine ⟨(DerivedCategory.Plus.homologyFunctor _ n).mapIso
    (((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).mapIso
      ((etaleModuleDerivedDirectImage.{u, 0} (ZMod ℓ) jc.toBase).mapIso e2)) ≪≫
      (((etaleModuleDerivedGlobalSectionsCompIso (ZMod ℓ) jc.toBase).app M).symm ≪≫
      ((etaleModuleDerivedGlobalSectionsCompIso (ZMod ℓ) jc.immersion).app K).symm))⟩

section ProdKummer

open Stacks.EtaleCohomology.Purity

/-- The product of the coordinates, `𝔸^m ⟶ 𝔸¹`. -/
noncomputable def prodMap (K : Type u) [Field K] (m : ℕ) :
    𝔸(ULift.{u} (Fin m); Spec (.of K)) ⟶ affineLine K :=
  AffineSpace.homOfVector (𝔸(ULift.{u} (Fin m); Spec (.of K)) ↘ Spec (.of K))
    (fun _ => ∏ k : Fin m, AffineSpace.coord (Spec (.of K)) (ULift.up k))

/-- The `i`-th coordinate projection, `𝔸^k ⟶ 𝔸¹`. -/
noncomputable def coordMap (K : Type u) [Field K] (k : ℕ) (i : Fin k) :
    𝔸(ULift.{u} (Fin k); Spec (.of K)) ⟶ affineLine K :=
  AffineSpace.homOfVector (𝔸(ULift.{u} (Fin k); Spec (.of K)) ↘ Spec (.of K))
    (fun _ => AffineSpace.coord (Spec (.of K)) (ULift.up i))

/-- `∏` over `Fin 1` of coordinates: `prodMap K 1` is the identity of `𝔸¹`. -/
theorem prodMap_one (K : Type u) [Field K] : prodMap K 1 = 𝟙 _ := by
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · simp [prodMap]
  · obtain ⟨i⟩ := i
    simp [prodMap, Fin.fin_one_eq_zero i]

theorem prodMap_appTop_coordinate (K : Type u) [Field K] (m : ℕ) :
    (prodMap K m).appTop (coordinate K) =
      ∏ k : Fin m, AffineSpace.coord (Spec (.of K)) (ULift.up k) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

theorem coordMap_appTop_coordinate (K : Type u) [Field K] (k : ℕ) (i : Fin k) :
    (coordMap K k i).appTop (coordinate K) = AffineSpace.coord (Spec (.of K)) (ULift.up i) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

theorem coordMap_eq_reindex (K : Type u) [Field K] (k : ℕ) (i : Fin k) :
    coordMap K k i = AffineSpace.reindex (n := ULift.{u} (Fin k)) (m := ULift.{u} (Fin 1))
      (fun _ => ⟨i⟩) (Spec (.of K)) := by
  refine AffineSpace.hom_ext ?_ fun j => ?_
  · simp [coordMap]
  · simp [coordMap, Subsingleton.elim j ⟨0⟩]

theorem smooth_coordMap (K : Type u) [Field K] (k : ℕ) (i : Fin k) : Smooth (coordMap K k i) := by
  rw [coordMap_eq_reindex]
  exact smooth_reindex_of_injective K (fun _ => i) (fun a b _ => Subsingleton.elim a b)

section
variable (K : Type u) [Field K] (n : ℕ)

/-- the finset of the first `n` coordinates -/
noncomputable def initCoords : Finset (ULift.{u} (Fin (n + 1))) :=
  Finset.univ.erase (ULift.up (Fin.last n))

/-- `V = D(x_1 ⋯ x_n) ⊂ 𝔸^{n+1}`. -/
noncomputable abbrev initOpen : (𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K))).Opens :=
  tauV K (initCoords n)

theorem initOpen_ι_prodMap :
    (initOpen K n).ι ≫ prodMap K (n + 1) =
      tauHom K (ULift.up (Fin.last n)) (initCoords n)
        (((isUnit_tauProd K (initCoords n)).unit : Γ((tauV K (initCoords n)).toScheme, ⊤)ˣ) :
          Γ((tauV K (initCoords n)).toScheme, ⊤)) ≫ coordMap K (n + 1) (Fin.last n) := by
  classical
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · simp only [Category.assoc, prodMap, coordMap, AffineSpace.homOfVector_over, tauHom]
  · obtain ⟨i, hi⟩ := i
    have hi0 : i = 0 := by omega
    subst hi0
    change (initOpen K n).ι.appTop ((prodMap K (n + 1)).appTop (coordinate K)) =
      (tauHom K _ _ _).appTop ((coordMap K (n + 1) (Fin.last n)).appTop (coordinate K))
    rw [prodMap_appTop_coordinate, coordMap_appTop_coordinate, tauHom_appTop_coord, map_prod]
    have hL : ∏ x : Fin (n + 1), (initOpen K n).ι.appTop
        (AffineSpace.coord (Spec (.of K)) (ULift.up x)) =
        ∏ x : ULift.{u} (Fin (n + 1)), tauCoord K (initCoords n) x :=
      Equiv.prod_comp (Equiv.ulift.symm : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)))
        (tauCoord K (initCoords n))
    rw [hL, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (ULift.up (Fin.last n))),
      if_pos rfl]
    congr 1
    rw [IsUnit.unit_spec, prodCoord, map_prod]
    rfl

theorem not_mem_initCoords : (ULift.up (Fin.last n) : ULift.{u} (Fin (n + 1))) ∉ initCoords n := by
  simp [initCoords]

/-- On `V = D(x_1 ⋯ x_n) ⊂ 𝔸^{n+1}` the function `y = x_1 ⋯ x_{n+1}` is smooth
(`y = u · x_{n+1}` with `u` a unit; `τ : (x', t) ↦ (x', u t)` is an automorphism of `V`). -/
instance smooth_initOpen_ι_prodMap : Smooth ((initOpen K n).ι ≫ prodMap K (n + 1)) := by
  rw [initOpen_ι_prodMap]
  haveI := smooth_tauHom (K := K) (i0 := ULift.up (Fin.last n)) (R := initCoords n)
    (not_mem_initCoords n)
  haveI := smooth_coordMap K (n + 1) (Fin.last n)
  infer_instance

/-- **Step 1a.** On `V = D(x_1 ⋯ x_n)`, the stalks of `R^q (j_V)_* (y^* L₀)` vanish at geometric
points with `y = 0`, where `j_V : {y ≠ 0} ↪ V`. -/
theorem isZero_stalk_rightDerived_initOpen {ℓ : ℕ} [IsSepClosed K]
    (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀) (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ (initOpen K n).toScheme)
    (hz : Set.range (z ≫ (initOpen K n).ι ≫ prodMap K (n + 1)).base ⊆
      ((punctured K : Set (affineLine K)))ᶜ) :
    IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (((initOpen K n).ι ≫ prodMap K (n + 1)) ⁻¹ᵁ punctured K).ι).rightDerived q).obj
        ((smallEtalePullbackAb (((initOpen K n).ι ≫ prodMap K (n + 1)) ∣_ punctured K)).obj L₀))) :=
  isZero_stalk_rightDerived_pullback_of_isQuadraticKummerSheaf hℓ0 hℓ hodd _ hL₀ q z hz

end

/-- **Leray for the factorization `j = g ≫ V.ι`, `V = D(x₁⋯x_n) ⊂ 𝔸^{n+1}`.**  Let `g : U_V ↪ V` be
the inclusion of `{y ≠ 0}`, `y = x₁⋯x_{n+1}`.  Since the higher direct images `R^p g_* (y^*L₀)`
vanish stalkwise (smooth case at points with `y = 0`, open immersion at points with `y ≠ 0`),
`R^q (g ≫ V.ι)_* (y^*L₀) ≅ R^q (V.ι)_* (g_* y^*L₀)`. -/
theorem nonempty_rightDerived_comp_initOpen (K : Type u) [Field K] (n : ℕ) [IsSepClosed K]
    {ℓ : ℕ} (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀) (q : ℕ) :
    Nonempty
      (((smallEtalePushforwardAb ((((initOpen K n).ι ≫ prodMap K (n + 1)) ⁻¹ᵁ punctured K).ι ≫
          (initOpen K n).ι)).rightDerived q).obj
        ((smallEtalePullbackAb (((initOpen K n).ι ≫ prodMap K (n + 1)) ∣_ punctured K)).obj L₀) ≅
       ((smallEtalePushforwardAb (initOpen K n).ι).rightDerived q).obj
        ((smallEtalePushforwardAb
          ((((initOpen K n).ι ≫ prodMap K (n + 1)) ⁻¹ᵁ punctured K).ι)).obj
          ((smallEtalePullbackAb (((initOpen K n).ι ≫ prodMap K (n + 1)) ∣_ punctured K)).obj
            L₀))) := by
  refine nonempty_rightDerived_pushforward_comp_iso_of_isZero_stalk _ _ _ (fun p hp y => ?_) q
  by_cases hy : (y.hom ≫ (initOpen K n).ι ≫ prodMap K (n + 1)).base
      (IsLocalRing.closedPoint y.residueField) ∈ punctured K
  · refine isZero_stalk_rightDerived_smallEtalePushforwardAb_of_isOpenImmersion _ y ?_ _ p hp
    rw [Scheme.Opens.range_ι]
    exact hy
  · haveI : IsSepClosed y.residueField := inferInstance
    refine isZero_stalk_rightDerived_initOpen K n hℓ0 hℓ hodd hL₀ p y.hom ?_
    rintro _ ⟨t, rfl⟩
    have : t = IsLocalRing.closedPoint y.residueField := Subsingleton.elim _ _
    subst this
    exact hy

/-- **Stalk vanishing of `R^q j_*` is invariant under an isomorphism of the source over the base.**
If `α : U' ≅ U` with `α ≫ j = j'` and `F' ≅ α⁻¹ F`, then `R^q j_* F` and `R^q j'_* F'` have the
same stalks (up to isomorphism): the base change map of the square with legs `𝟙` and `α` is
invertible since both inverse images are equivalences. -/
theorem isZero_stalk_rightDerived_of_iso {U' U X : Scheme.{u}} (j : U ⟶ X) (j' : U' ⟶ X)
    (α : U' ⟶ U) [IsIso α] (hα : α ≫ j = j')
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u + 1})
    (F' : Sheaf U'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (e : F' ≅ (smallEtalePullbackAb α).obj F) (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X)
    (h : IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb j').rightDerived q).obj F'))) :
    IsZero ((smallEtaleStalkAb z).obj (((smallEtalePushforwardAb j).rightDerived q).obj F)) := by
  have w : j' ≫ 𝟙 X = α ≫ j := by simp [hα]
  haveI : UniversalHomeomorphism (𝟙 X) := universalHomeomorphism_of_isIso _
  haveI : UniversalHomeomorphism α := universalHomeomorphism_of_isIso _
  haveI : IsIso ((higherBaseChangeMapAb (𝟙 X) j j' α w q).app F) := by
    rw [isIso_higherBaseChangeMapAb_app_iff]
    haveI := isIso_smallEtaleDerivedBaseChangeAb_of_universalHomeomorphism (𝟙 X) j j' α w
    infer_instance
  have h1 : IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb j').rightDerived q).obj ((smallEtalePullbackAb α).obj F))) :=
    h.of_iso ((smallEtaleStalkAb z).mapIso
      (((smallEtalePushforwardAb j').rightDerived q).mapIso e)).symm
  have h2 : IsZero ((smallEtaleStalkAb z).obj
      ((smallEtalePullbackAb (𝟙 X)).obj
        (((smallEtalePushforwardAb j).rightDerived q).obj F))) :=
    h1.of_iso ((smallEtaleStalkAb z).mapIso
      (asIso ((higherBaseChangeMapAb (𝟙 X) j j' α w q).app F)))
  have h3 : IsZero ((smallEtaleStalkAb (z ≫ 𝟙 X)).obj
      (((smallEtalePushforwardAb j).rightDerived q).obj F)) :=
    h2.of_iso ((smallEtalePullbackStalkAbIso (𝟙 X) z).app _).symm
  simpa using h3

/-- **Transport of stalks of `R^q ι_*` along isomorphisms of source and target.**
Given isomorphisms `β : V ≅ Y`, `α : X ≅ X'` with `ι ≫ α.hom = β.hom ≫ h` and
`F ≅ β^* G`, the stalk of `R^q ι_* F` at `z` is isomorphic to the stalk of `R^q h_* G` at
`z ≫ α.hom` (the base change map of the square is invertible since `α`, `β` are isos). -/
theorem nonempty_stalk_rightDerived_iso_of_isos {V Y X X' : Scheme.{u}} (ι : V ⟶ X) (h : Y ⟶ X')
    (β : V ≅ Y) (α : X ≅ X') (w : ι ≫ α.hom = β.hom ≫ h)
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})
    (F : Sheaf V.smallEtaleTopology AddCommGrpCat.{u + 1})
    (e : F ≅ (smallEtalePullbackAb β.hom).obj G) (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X) :
    Nonempty ((smallEtaleStalkAb z).obj (((smallEtalePushforwardAb ι).rightDerived q).obj F) ≅
      (smallEtaleStalkAb (z ≫ α.hom)).obj (((smallEtalePushforwardAb h).rightDerived q).obj G)) := by
  haveI : UniversalHomeomorphism α.hom := universalHomeomorphism_of_isIso _
  haveI : UniversalHomeomorphism β.hom := universalHomeomorphism_of_isIso _
  haveI : IsIso ((higherBaseChangeMapAb α.hom h ι β.hom w q).app G) := by
    rw [isIso_higherBaseChangeMapAb_app_iff]
    haveI := isIso_smallEtaleDerivedBaseChangeAb_of_universalHomeomorphism α.hom h ι β.hom w
    infer_instance
  exact ⟨(smallEtaleStalkAb z).mapIso
      (((smallEtalePushforwardAb ι).rightDerived q).mapIso e) ≪≫
    (smallEtaleStalkAb z).mapIso
      (asIso ((higherBaseChangeMapAb α.hom h ι β.hom w q).app G)).symm ≪≫
    ((smallEtalePullbackStalkAbIso α.hom z).app _)⟩

/-- `{y ≠ 0}` lies in `V = D(x₁ ⋯ x_n)`: the two opens `U_V` and `U` have the same image in `𝔸^{n+1}`. -/
theorem range_initOpen_ι_eq (K : Type u) [Field K] (n : ℕ) :
    Set.range ((((initOpen K n).ι ≫ prodMap K (n + 1)) ⁻¹ᵁ punctured K).ι ≫
        (initOpen K n).ι).base =
      Set.range (prodMap K (n + 1) ⁻¹ᵁ punctured K).ι.base := by
  simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp,
    Scheme.Opens.range_ι]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact w.2
  · intro hx
    have hxV : x ∈ initOpen K n := by
      have h1 : x ∈ (𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K))).basicOpen
          ((prodMap K (n + 1)).appTop (coordinate K)) := by
        rw [← Scheme.preimage_basicOpen_top]
        exact hx
      rw [prodMap_appTop_coordinate] at h1
      have hL : ∏ k : Fin (n + 1), AffineSpace.coord (Spec (.of K)) (ULift.up k) =
          ∏ k : ULift.{u} (Fin (n + 1)), AffineSpace.coord (Spec (.of K)) k :=
        Equiv.prod_comp (Equiv.ulift.symm : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)))
          (fun k => AffineSpace.coord (Spec (.of K)) k)
      rw [hL, ← Finset.mul_prod_erase Finset.univ _
        (Finset.mem_univ (ULift.up (Fin.last n))), Scheme.basicOpen_mul] at h1
      exact h1.2
    exact ⟨⟨⟨x, hxV⟩, hx⟩, rfl⟩

/-- Transport along `U_V ≅ U`: `U_V = (V.ι ≫ y)⁻¹ 𝔾_m` and `U = y⁻¹ 𝔾_m` are canonically
isomorphic over `𝔸^{n+1}` (both are the open `{y ≠ 0}`, which lies in `V`), compatibly with the
pulled-back sheaves; so stalk vanishing of `R^q (g ≫ V.ι)_*` on `U_V` gives that of `R^q j_*`
on `U`. -/
theorem isZero_stalk_rightDerived_prodMap_of_initOpen (K : Type u) [Field K] (n : ℕ)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}} (q : ℕ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)))
    (h : IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb ((((initOpen K n).ι ≫ prodMap K (n + 1)) ⁻¹ᵁ punctured K).ι ≫
          (initOpen K n).ι)).rightDerived q).obj
        ((smallEtalePullbackAb (((initOpen K n).ι ≫ prodMap K (n + 1)) ∣_ punctured K)).obj
          L₀)))) :
    IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (prodMap K (n + 1) ⁻¹ᵁ punctured K).ι).rightDerived q).obj
        ((smallEtalePullbackAb (prodMap K (n + 1) ∣_ punctured K)).obj L₀))) := by
  set V := initOpen K n
  set y := prodMap K (n + 1)
  let α : (((V.ι ≫ y) ⁻¹ᵁ punctured K)).toScheme ≅ (y ⁻¹ᵁ punctured K).toScheme :=
    IsOpenImmersion.isoOfRangeEq _ _ (range_initOpen_ι_eq K n)
  have hα : α.hom ≫ (y ⁻¹ᵁ punctured K).ι = ((V.ι ≫ y) ⁻¹ᵁ punctured K).ι ≫ V.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hg : (V.ι ≫ y) ∣_ punctured K = α.hom ≫ (y ∣_ punctured K) := by
    rw [← cancel_mono (punctured K).ι]
    simp only [Category.assoc, morphismRestrict_ι]
    rw [← Category.assoc α.hom, hα]
    simp
  refine isZero_stalk_rightDerived_of_iso _ _ α.hom hα _ _ ?_ q z h
  exact eqToIso (by rw [hg]) ≪≫
    ((smallEtalePullbackAbCompIso α.hom (y ∣_ punctured K)).app L₀).symm


end ProdKummer

end ChowlaDraft
