module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Extensive
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkOfDerivedPushforward
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleDerivedSectionsRestrictionComp
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleUnboundedDerivations
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedPushforwardStalkSpecialization
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.Existence
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Exactness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.ConstantSheafOverField
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleSectionsPullbackRestriction
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZeroUnique

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Additivity of derived sections over a finite disjoint union of the base

Auxiliary results for `ChowlaDraft.Pencil.isIsoRestriction_iff_of_isColimit`: an abstract criterion
for a morphism of finite products to be invertible, the van Kampen property of finite coproducts of
schemes, the comparison of restriction along a composite, and the statement that
`RΓ(⨿ Z_j, N) = ∏ RΓ(Z_j, ι_j⁻¹ N)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil


/-- Isomorphism invariance of "being a product fan". -/
def isLimitFanOfIso {C : Type*} [Category* C] {J : Type*} {X X' : C} {A A' : J → C}
    (π : ∀ j, X ⟶ A j) (π' : ∀ j, X' ⟶ A' j) (a : X' ≅ X) (b : ∀ j, A j ≅ A' j)
    (h : ∀ j, π' j = a.hom ≫ π j ≫ (b j).hom) (hF : IsLimit (Fan.mk X π)) :
    IsLimit (Fan.mk X' π') :=
  Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift hF (fun j => s.proj j ≫ (b j).inv) ≫ a.inv)
    (fun s j => by
      have h1 : Fan.IsLimit.lift hF (fun j => s.proj j ≫ (b j).inv) ≫ π j = s.proj j ≫ (b j).inv :=
        Fan.IsLimit.fac hF (fun j => s.proj j ≫ (b j).inv) j
      change ((Fan.IsLimit.lift hF (fun j => s.proj j ≫ (b j).inv) ≫ a.inv) ≫ π' j) = _
      rw [h j, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h1]
      simp)
    (fun s m hm => by
      rw [Iso.eq_comp_inv]
      refine Fan.IsLimit.hom_ext hF _ _ fun j => ?_
      have h1 : Fan.IsLimit.lift hF (fun j => s.proj j ≫ (b j).inv) ≫ π j = s.proj j ≫ (b j).inv :=
        Fan.IsLimit.fac hF (fun j => s.proj j ≫ (b j).inv) j
      change (m ≫ a.hom) ≫ π j = _ ≫ π j
      rw [h1, Category.assoc, ← cancel_mono (b j).hom, Category.assoc, Category.assoc]
      have hj : m ≫ π' j = s.proj j := hm j
      rw [h j] at hj
      simpa using hj)

/-- The "inclusion" `A j ⟶ X` into a product, with components `δ_{jk}`. -/
theorem exists_single_of_isLimit_fan {C : Type*} [Category C] [Preadditive C] {J : Type*}
    {X : C} {A : J → C} (π : ∀ j, X ⟶ A j) (hF : IsLimit (Fan.mk X π)) (j : J) :
    ∃ s : A j ⟶ X, s ≫ π j = 𝟙 _ ∧ ∀ k, k ≠ j → s ≫ π k = 0 := by
  classical
  refine ⟨Fan.IsLimit.lift hF (fun k => if h : j = k then eqToHom (congrArg A h) else (0 : A j ⟶ A k)), ?_, ?_⟩
  · have := Fan.IsLimit.fac hF (fun k => if h : j = k then eqToHom (congrArg A h) else (0 : A j ⟶ A k)) j
    simpa using this
  · intro k hk
    have := Fan.IsLimit.fac hF (fun k => if h : j = k then eqToHom (congrArg A h) else (0 : A j ⟶ A k)) k
    simpa [Ne.symm hk] using this

/-- A morphism between finite products in a preadditive category which commutes with the
projections is invertible iff each component is. -/
theorem isIso_iff_of_isLimit_fan {C : Type*} [Category C] [Preadditive C] {J : Type*}
    {X X' : C} {A A' : J → C} (π : ∀ j, X ⟶ A j) (π' : ∀ j, X' ⟶ A' j)
    (hF : IsLimit (Fan.mk X π)) (hF' : IsLimit (Fan.mk X' π'))
    (φ : X ⟶ X') (ψ : ∀ j, A j ⟶ A' j) (h : ∀ j, φ ≫ π' j = π j ≫ ψ j) :
    IsIso φ ↔ ∀ j, IsIso (ψ j) := by
  classical
  constructor
  · intro hφ j
    obtain ⟨ι, hι, hι0⟩ := exists_single_of_isLimit_fan π hF j
    obtain ⟨ι', hι', hι'0⟩ := exists_single_of_isLimit_fan π' hF' j
    have hcomm : ι ≫ φ = ψ j ≫ ι' := by
      refine Fan.IsLimit.hom_ext hF' _ _ fun k => ?_
      change (ι ≫ φ) ≫ π' k = (ψ j ≫ ι') ≫ π' k
      rw [Category.assoc, h k, ← Category.assoc, Category.assoc (ψ j)]
      by_cases hk : k = j
      · subst hk; simp [hι, hι']
      · simp [hι0 k hk, hι'0 k hk]
    refine ⟨ι' ≫ inv φ ≫ π j, ?_, ?_⟩
    · rw [← Category.assoc, ← Category.assoc, ← hcomm]
      simp [hι]
    · rw [Category.assoc, Category.assoc, ← h j]
      simp [hι']
  · intro hψ
    have hfac : ∀ j, Fan.IsLimit.lift hF (fun j => π' j ≫ inv (ψ j)) ≫ π j = π' j ≫ inv (ψ j) :=
      Fan.IsLimit.fac hF _
    refine ⟨Fan.IsLimit.lift hF (fun j => π' j ≫ inv (ψ j)), ?_, ?_⟩
    · refine Fan.IsLimit.hom_ext hF _ _ fun j => ?_
      change (_ ≫ _) ≫ π j = 𝟙 X ≫ π j
      rw [Category.assoc, hfac, ← Category.assoc, h]
      simp
    · refine Fan.IsLimit.hom_ext hF' _ _ fun j => ?_
      change (_ ≫ _) ≫ π' j = 𝟙 X' ≫ π' j
      rw [Category.assoc, h, ← Category.assoc, hfac]
      simp

instance preservesZeroMorphisms_smallEtalePullbackAb {X Y : Scheme.{u}} (j : Y ⟶ X) :
    (smallEtalePullbackAb j).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

/-- Inverse image along an open immersion carries K-injective complexes of abelian étale sheaves to
K-injective complexes: its left adjoint, extension by zero, is exact. -/
theorem isKInjective_pullbackAb_obj {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (I : CochainComplex (Sheaf X.smallEtaleTopology Ab.{u + 1}) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((smallEtalePullbackAb j).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  have h1 : (extensionByZero.{u, 0} j).Additive := inferInstance
  have h2 : PreservesFiniteLimits (extensionByZero.{u, 0} j) := inferInstance
  have h3 : PreservesFiniteColimits (extensionByZero.{u, 0} j) := inferInstance
  have h4 : (smallEtalePullbackAb j).Additive := inferInstance
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact (smallEtalePullbackAb j)
    (extensionByZero.{u, 0} j) (extensionByZeroPullbackAdj j) I

/-- A pointwise product fan of functors gives a product fan on complexes. -/
def isLimitFanMapHomologicalComplex {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] {J : Type*} (F : A ⥤ B) (H : J → (A ⥤ B)) [F.PreservesZeroMorphisms]
    [∀ j, (H j).PreservesZeroMorphisms] (r : ∀ j, F ⟶ H j)
    (hr : ∀ M, IsLimit (Fan.mk (F.obj M) (fun j => (r j).app M)))
    {ι : Type*} (c : ComplexShape ι) (I : HomologicalComplex A c) :
    IsLimit (Fan.mk ((F.mapHomologicalComplex c).obj I)
      (fun j => (NatTrans.mapHomologicalComplex (r j) c).app I)) := by
  refine HomologicalComplex.isLimitOfEval _ _ fun n => ?_
  let α : (Discrete.functor fun j => (H j).obj (I.X n)) ≅
      Discrete.functor (fun j => ((H j).mapHomologicalComplex c).obj I) ⋙
        HomologicalComplex.eval B c n := Discrete.natIso fun _ => Iso.refl _
  let e : (Cone.postcompose α.hom).obj (Fan.mk (F.obj (I.X n)) fun j => (r j).app (I.X n)) ≅
      (HomologicalComplex.eval B c n).mapCone
        (Fan.mk ((F.mapHomologicalComplex c).obj I)
          fun j => (NatTrans.mapHomologicalComplex (r j) c).app I) :=
    Cone.ext (Iso.refl _) (by rintro ⟨j⟩; simp [α] <;> exact (Category.comp_id ((r j).app (I.X n))).trans (Category.id_comp _).symm)
  exact (IsLimit.equivOfNatIsoOfIso α _ _ e) (hr (I.X n))

section Derived

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {P : Scheme.{u}} {J : Type u} [Finite J] {Z : J → Scheme.{u}} (ι : ∀ j, Z j ⟶ P)
  [∀ j, IsOpenImmersion (ι j)]

/-- The statement of the theorem for `N` a K-injective complex, given the sheaf-level
statement. -/
theorem nonempty_isLimit_fan_derivedGlobalSections_of_isKInjective
    (hS : ∀ M : Sheaf P.smallEtaleTopology Ab.{u + 1}, IsLimit (Fan.mk
      ((Sheaf.Γ P.smallEtaleTopology Ab.{u + 1}).obj M)
      (fun j => (smallEtaleGlobalSectionsRestrictionAb (ι j)).app M)))
    (I : CochainComplex (Sheaf P.smallEtaleTopology Ab.{u + 1}) ℤ) [I.IsKInjective] :
    Nonempty (IsLimit (Fan.mk ((smallEtaleDerivedGlobalSections P).obj
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)))
      (fun j => (smallEtaleDerivedGlobalSectionsRestriction (ι j)).app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))))) := by
  classical
  haveI := Fintype.ofFinite J
  let c := ComplexShape.up ℤ
  let J' := (HomotopyCategory.quotient (Sheaf P.smallEtaleTopology Ab.{u + 1}) c).obj I
  have hC := isLimitFanMapHomologicalComplex (Sheaf.Γ P.smallEtaleTopology Ab.{u + 1})
    (fun j => smallEtalePullbackAb (ι j) ⋙ Sheaf.Γ (Z j).smallEtaleTopology Ab.{u + 1})
    (fun j => smallEtaleGlobalSectionsRestrictionAb (ι j)) hS c I
  have hQ := isLimitFanMkObjOfIsLimit
    (HomotopyCategory.quotient (Ab.{u + 1}) c ⋙ DerivedCategory.Qh)
    (fun j => (((smallEtalePullbackAb (ι j) ⋙ Sheaf.Γ (Z j).smallEtaleTopology Ab.{u + 1}
      ).mapHomologicalComplex c).obj I))
    (fun j => (NatTrans.mapHomologicalComplex (smallEtaleGlobalSectionsRestrictionAb (ι j)) c).app I)
    hC
  have hηP : IsIso ((smallEtaleDerivedGlobalSectionsUnit P).app J') :=
    Stacks.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective _ _ _ _ I inferInstance
  have hK : ∀ j, IsIso ((smallEtaleDerivedGlobalSectionsUnit (Z j)).app
      (((smallEtalePullbackAb (ι j)).mapHomotopyCategory c).obj J')) := fun j =>
    have := isKInjective_pullbackAb_obj (ι j) I
    Stacks.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective _ _ _ _
      ((smallEtalePullbackAb (ι j)).mapHomologicalComplex c |>.obj I) inferInstance
  refine ⟨isLimitFanOfIso _ _ (asIso ((smallEtaleDerivedGlobalSectionsUnit P).app J')).symm
    (fun j => DerivedCategory.Qh.mapIso ((Functor.mapHomotopyCategoryCompIso (Iso.refl
        (smallEtalePullbackAb (ι j) ⋙ Sheaf.Γ (Z j).smallEtaleTopology Ab.{u + 1})) c).app J').symm
      ≪≫ (@asIso _ _ _ _ _ (hK j)) ≪≫
      (smallEtaleDerivedGlobalSections (Z j)).mapIso
        (((smallEtalePullbackAb (ι j)).mapDerivedCategoryFactorsh.app J').symm))
    (fun j => ?_) hQ⟩
  rw [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp]
  have fac := smallEtaleDerivedGlobalSectionsRestriction_fac_app (ι j) J'
  rw [fac]
  simp only [Stacks.DerivedFunctor.mapHomotopyCategoryOfComp, NatTrans.comp_app,
    Functor.map_comp, Category.assoc]
  rfl

/-- The statement of the theorem, given the sheaf-level statement: `Γ(P, M)` is the product of the
`Γ(Z_j, ι_j⁻¹ M)`. -/
theorem nonempty_isLimit_fan_derivedGlobalSections_of_sheaf
    (hS : ∀ M : Sheaf P.smallEtaleTopology Ab.{u + 1}, IsLimit (Fan.mk
      ((Sheaf.Γ P.smallEtaleTopology Ab.{u + 1}).obj M)
      (fun j => (smallEtaleGlobalSectionsRestrictionAb (ι j)).app M)))
    (N : smallEtaleDerivedCategory P) :
    Nonempty (IsLimit (Fan.mk ((smallEtaleDerivedGlobalSections P).obj N)
      (fun j => (smallEtaleDerivedGlobalSectionsRestriction (ι j)).app N))) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := Stacks.Cohomology.UnboundedComplexes.exists_isKInjective_iso
    (DerivedCategory.Qh (C := Sheaf P.smallEtaleTopology Ab.{u + 1})) N
  obtain ⟨hl⟩ := nonempty_isLimit_fan_derivedGlobalSections_of_isKInjective ι hS I
  refine ⟨isLimitFanOfIso _ _ ((smallEtaleDerivedGlobalSections P).mapIso e.symm)
    (fun j => (smallEtaleDerivedPullbackAb (ι j) ⋙ smallEtaleDerivedGlobalSections (Z j)).mapIso e)
    (fun j => ?_) hl⟩
  have := (smallEtaleDerivedGlobalSectionsRestriction (ι j)).naturality e.inv
  simp only [Iso.symm_hom, Functor.mapIso_hom, Functor.comp_map] at this ⊢
  rw [reassoc_of% this, ← Functor.map_comp, ← Functor.map_comp]
  simp

end Derived

/-- The coproduct inclusions of a coproduct of schemes are open immersions. -/
theorem isOpenImmersion_of_isColimit_cofan {P : Scheme.{u}} {J : Type u} (Z : J → Scheme.{u})
    (ι : ∀ j, Z j ⟶ P) (hι : IsColimit (Cofan.mk P ι)) (j : J) : IsOpenImmersion (ι j) := by
  have e : Sigma.ι Z j ≫
      ((colimit.isColimit (Discrete.functor Z)).coconePointUniqueUpToIso hι).hom = ι j :=
    (colimit.isColimit (Discrete.functor Z)).comp_coconePointUniqueUpToIso_hom hι ⟨j⟩
  rw [← e]
  infer_instance

/-- `smallEtaleSectionsPullbackAb` depends only on the equality class of `r`. -/
theorem smallEtaleSectionsPullbackAb_congr {Z T : Scheme.{u}} (p : T ⟶ Z) (W : Z.Etale)
    {r r' : T ⟶ W.left} (e : r = r') (hr : r ≫ W.hom = p) (hr' : r' ≫ W.hom = p) :
    smallEtaleSectionsPullbackAb p W r hr = smallEtaleSectionsPullbackAb p W r' hr' := by
  subst e; rfl

/-- **Sheaf-level additivity**: global sections of an abelian étale sheaf on `⨿ Z_j` are the
product of the global sections of the restrictions to the `Z_j`. -/
theorem nonempty_isLimit_fan_globalSectionsRestrictionAb {P : Scheme.{u}} {J : Type u}
    (Z : J → Scheme.{u}) (ι : ∀ j, Z j ⟶ P) (hι : IsColimit (Cofan.mk P ι))
    (M : Sheaf P.smallEtaleTopology Ab.{u + 1}) :
    Nonempty (IsLimit (Fan.mk ((Sheaf.Γ P.smallEtaleTopology Ab.{u + 1}).obj M)
      (fun j => (smallEtaleGlobalSectionsRestrictionAb (ι j)).app M))) := by
  have hopen := isOpenImmersion_of_isColimit_cofan Z ι hι
  let V : J → P.Etale := fun j => Scheme.Etale.mk (ι j)
  let W : P.Etale := Scheme.Etale.mk (𝟙 P)
  let π : ∀ j, V j ⟶ W := fun j => MorphismProperty.Over.homMk (ι j) (by simp [V, W]) trivial
  let e : W.left ≅ ∐ fun j => (V j).left :=
    ((colimit.isColimit (Discrete.functor Z)).coconePointUniqueUpToIso hι).symm
  have he : ∀ j, Sigma.ι (fun j => (V j).left) j ≫ e.inv = (π j).left := fun j =>
    (colimit.isColimit (Discrete.functor Z)).comp_coconePointUniqueUpToIso_hom hι ⟨j⟩
  have hfan := AlgebraicGeometry.Scheme.Etale.isLimitFanSectionsOfIsoSigma M π e he
  have hiso : ∀ j, IsIso ((smallEtaleSectionsPullbackAb (ι j) (V j) (𝟙 (Z j)) (by simp [V])).app M) :=
    fun j => isIso_smallEtaleSectionsPullbackAb_app_of_isIso (ι j) (V j) (𝟙 (Z j)) _ (IsIso.id _) M
  refine ⟨isLimitFanOfIso _ _ ((Sheaf.ΓNatIsoSheafSections P.smallEtaleTopology Ab.{u + 1}
    (isTerminalEtaleMkId P)).app M) (fun j => @asIso _ _ _ _ _ (hiso j)) (fun j => ?_) hfan⟩
  have key := map_comp_smallEtaleSectionsPullbackAb (ι j) (V j) (𝟙 (Z j)) (π j) (Category.id_comp _)
    (by change (𝟙 (Z j) ≫ ι j) ≫ 𝟙 P = ι j; simp)
  have key2 := smallEtaleSectionsPullbackAb_congr (ι j) W (r := 𝟙 (Z j) ≫ (π j).left)
    (r' := ι j) (Category.id_comp _)
    (by change (𝟙 (Z j) ≫ ι j) ≫ 𝟙 P = ι j; simp) (Category.comp_id _)
  have key3 := congrArg (fun t => t.app M) (key.trans key2)
  simp only [NatTrans.comp_app] at key3
  change (Sheaf.ΓNatIsoSheafSections P.smallEtaleTopology Ab.{u + 1}
      (isTerminalEtaleMkId P)).hom.app M ≫ _ = _
  rw [← key3]
  rfl

/-- **Additivity of `RΓ` over a finite disjoint union of the base**: for `P = ⨿ Z_j` the
restriction maps `RΓ(P, N) ⟶ RΓ(Z_j, ι_j⁻¹ N)` exhibit `RΓ(P, N)` as the product. -/
theorem nonempty_isLimit_fan_derivedGlobalSections {P : Scheme.{u}} {J : Type u} [Finite J]
    (Z : J → Scheme.{u}) (ι : ∀ j, Z j ⟶ P) (hι : IsColimit (Cofan.mk P ι))
    (N : smallEtaleDerivedCategory P) :
    Nonempty (IsLimit (Fan.mk ((smallEtaleDerivedGlobalSections P).obj N)
      (fun j => (smallEtaleDerivedGlobalSectionsRestriction (ι j)).app N))) := by
  have := isOpenImmersion_of_isColimit_cofan Z ι hι
  exact nonempty_isLimit_fan_derivedGlobalSections_of_sheaf ι
    (fun M => (nonempty_isLimit_fan_globalSectionsRestrictionAb Z ι hι M).some) N

/-- Restriction of derived sections along a composite, in terms of the two factors. -/
theorem smallEtaleDerivedGlobalSectionsRestriction_comp_app {X Y Z : Scheme.{u}} (a : X ⟶ Y)
    (b : Y ⟶ Z) (M : smallEtaleDerivedCategory Z) :
    (smallEtaleDerivedGlobalSectionsRestriction (a ≫ b)).app M =
      (smallEtaleDerivedGlobalSectionsRestriction b).app M ≫
        (smallEtaleDerivedGlobalSectionsRestriction a).app
          ((smallEtaleDerivedPullbackAb b).obj M) ≫
        (smallEtaleDerivedGlobalSections X).map
          ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso a b)).hom.app M) := by
  rw [smallEtaleDerivedGlobalSectionsRestriction_comp]
  simp

/-- Restriction of derived sections along equal morphisms. -/
theorem smallEtaleDerivedGlobalSectionsRestriction_congr {X Z : Scheme.{u}} {f f' : X ⟶ Z}
    (e : f = f') (M : smallEtaleDerivedCategory Z) :
    (smallEtaleDerivedGlobalSectionsRestriction f).app M =
      (smallEtaleDerivedGlobalSectionsRestriction f').app M ≫
        (smallEtaleDerivedGlobalSections X).map
          (eqToHom (by rw [e])) := by
  subst e
  simp

/-- Base change of a finite coproduct of schemes is again a coproduct. -/
theorem nonempty_isColimit_cofan_pullback {P T : Scheme.{u}} {J : Type u} [Finite J]
    (Z : J → Scheme.{u}) (ι : ∀ j, Z j ⟶ P) (hι : IsColimit (Cofan.mk P ι)) (c : T ⟶ P)
    (Tj : J → Scheme.{u}) (g : ∀ j, Tj j ⟶ T) (cj : ∀ j, Tj j ⟶ Z j)
    (hpb : ∀ j, IsPullback (g j) (cj j) c (ι j)) :
    Nonempty (IsColimit (Cofan.mk T g)) := by
  have hvk := FinitaryExtensive.isVanKampen_finiteCoproducts (C := Scheme.{u})
    (F := Discrete.functor Z) hι
  refine (hvk (Cofan.mk T g) (Discrete.natTrans fun j => cj j.as) c ?_ ?_).mpr ?_
  · ext ⟨j⟩; exact (hpb j).w.symm
  · rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
    simpa using IsPullback.of_horiz_isIso (fst := 𝟙 (Tj i)) (snd := cj i) (f := cj i) (g := 𝟙 _)
      ⟨by simp⟩
  · rintro ⟨j⟩; exact hpb j


end ChowlaDraft.Pencil
