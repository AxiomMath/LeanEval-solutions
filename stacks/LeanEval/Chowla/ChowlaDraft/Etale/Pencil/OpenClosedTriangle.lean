module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZeroUnique
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.DerivedOpenClosedTriangle
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedPushforwardStalkSpecialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.IntegralDirectImageAcyclic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The open-closed triangle in `smallEtaleDerivedCategory`

Transport of Stacks 0GKL (`exists_distTriang_extensionByZero_etaleAbelianDirectImage`) to the
notation `derivedExtensionByZeroAb`, `smallEtaleDerivedPullbackAb`, `smallEtaleDerivedPushforwardAb`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] Stacks.Cohomology.DerivedLowerShriek.preservesFiniteColimits_abelianRestriction Stacks.Cohomology.DerivedLowerShriek.preservesColimits_abelianRestriction Stacks.Cohomology.DerivedLowerShriek.additive_abelianRestriction

universe u

namespace ChowlaDraft.Pencil

variable {Z U X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j]

universe v w

example [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v})]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}))
    (hij : Set.range j.base = (Set.range i.base)ᶜ) :
    ∃ δ, Triangle.mk (((extensionByZeroOfRestriction.{u, v} j).mapDerivedCategoryTransToId
          (extensionByZeroAdj.{u, v} j).counit).app K)
        (((etaleAbelianDirectImageOfInverseImage.{u, v} i).mapDerivedCategoryTransFromId
          (etaleAbelianInverseImageDirectImageAdj.{u, v} i).unit).app K) δ ∈
          distTriang (DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v})) :=
  exists_distTriang_extensionByZero_etaleAbelianDirectImage.{w, u, v} i j hij K

/-- The first vertex of the open-closed triangle: `j_! j^{-1}` on `D(X_ét)`. -/
def openVertexIso :
    (extensionByZeroOfRestriction.{u, 0} j).mapDerivedCategory ≅
      smallEtaleDerivedPullbackAb j ⋙ derivedExtensionByZeroAb j :=
  Functor.mapDerivedCategoryCompIsoOfIso (G := smallEtalePullbackAb j)
    (H := extensionByZero.{u, 0} j) (K := extensionByZeroOfRestriction.{u, 0} j)
    (Functor.isoWhiskerRight ((smallEtalePullbackAbIsoInverseImage j) ≪≫
      etaleAbelianInverseImageRestrictionIso.{u, 0} j) _)

/-- The third vertex of the open-closed triangle: `i_* i^{-1}` on `D(X_ét)`. -/
def closedVertexIso :
    (etaleAbelianDirectImageOfInverseImage.{u, 0} i).mapDerivedCategory ≅
      smallEtaleDerivedPullbackAb i ⋙ smallEtaleDerivedPushforwardAb i :=
  Functor.mapDerivedCategoryCompIsoOfIso (G := smallEtalePullbackAb i)
    (H := etaleAbelianDirectImage.{u, 0} i) (K := etaleAbelianDirectImageOfInverseImage.{u, 0} i)
    (Functor.isoWhiskerRight (smallEtalePullbackAbIsoInverseImage i) _) ≪≫
  Functor.isoWhiskerLeft _ (etaleAbelianDerivedDirectImageIso_of_isIntegralHom.{u, 0} i).symm

/-- **Open–closed triangle on `D(X_ét)`** (Stacks 0GKL): for `j` an open immersion and `i` a closed
immersion with complementary images, there is a distinguished triangle
`j_! j^{-1} K → K → i_* i^{-1} K → j_! j^{-1} K [1]`. -/
theorem exists_distTriang_openClosed (hij : Set.range j.base = (Set.range i.base)ᶜ)
    (K : smallEtaleDerivedCategory X) :
    ∃ T : Triangle (smallEtaleDerivedCategory X), T ∈ distTriang (smallEtaleDerivedCategory X) ∧
      Nonempty (T.obj₁ ≅ (derivedExtensionByZeroAb j).obj ((smallEtaleDerivedPullbackAb j).obj K)) ∧
      T.obj₂ = K ∧
      Nonempty (T.obj₃ ≅ (smallEtaleDerivedPushforwardAb i).obj
        ((smallEtaleDerivedPullbackAb i).obj K)) := by
  obtain ⟨δ, hδ⟩ := exists_distTriang_extensionByZero_etaleAbelianDirectImage.{_, u, 0} i j hij K
  exact ⟨_, hδ, ⟨(openVertexIso j).app K⟩, rfl, ⟨(closedVertexIso i).app K⟩⟩

section Stalk

variable {W X : Scheme.{u}} (jW : W ⟶ X) [IsOpenImmersion jW]

/-- A morphism of abelian sheaves whose inverse image along an open immersion `p` is invertible
is invertible on the stalk at every (separably closed) point factoring through `p`. -/
theorem isIso_smallEtaleStalkAb_map_of_isIso_pullbackAb' {Y : Scheme.{u}} (p : W ⟶ Y)
    [IsOpenImmersion p] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (CommRingCat.of Ω) ⟶ Y)
    (hx : Set.range x ⊆ Set.range p)
    {F G : Sheaf Y.smallEtaleTopology Ab.{u + 1}} (φ : F ⟶ G)
    [IsIso ((smallEtalePullbackAb p).map φ)] : IsIso ((smallEtaleStalkAb x).map φ) := by
  have hst := (NatIso.isIso_map_iff (smallEtalePullbackStalkAbIso p
    (IsOpenImmersion.lift p x hx)) φ).1
    (inferInstanceAs (IsIso ((smallEtaleStalkAb _).map ((smallEtalePullbackAb p).map φ))))
  rwa [IsOpenImmersion.lift_fac] at hst

/-- The counit `j_! j^{-1} N ⟶ N` is invertible on stalks at points lying in the image of `j`. -/
theorem isIso_derivedStalk_counit_of_range {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ X) (hx : ∀ q, x.base q ∈ Set.range jW.base)
    (N : smallEtaleDerivedCategory X) :
    IsIso ((smallEtaleDerivedStalkAb x).map ((derivedExtensionByZeroAdj jW).counit.app N)) := by
  have hpull : IsIso ((smallEtaleDerivedPullbackAb jW).map
      ((derivedExtensionByZeroAdj jW).counit.app N)) := by
    have := isIso_derivedExtensionByZeroAdj_unit jW
    exact isIso_of_hom_comp_eq_id _ ((derivedExtensionByZeroAdj jW).right_triangle_components N)
  have hsub : Set.range x ⊆ Set.range jW := by
    rintro _ ⟨q, rfl⟩
    exact hx q
  rw [DerivedCategory.isIso_iff]
  intro n
  have := ((smallEtalePullbackAb jW).isIso_homologyFunctor_map_mapDerivedCategory_map_iff
    ((derivedExtensionByZeroAdj jW).counit.app N) n).1
    (Functor.map_isIso (DerivedCategory.homologyFunctor _ n)
      ((smallEtaleDerivedPullbackAb jW).map ((derivedExtensionByZeroAdj jW).counit.app N)))
  exact ((smallEtaleStalkAb x).isIso_homologyFunctor_map_mapDerivedCategory_map_iff
    ((derivedExtensionByZeroAdj jW).counit.app N) n).2 <|
    isIso_smallEtaleStalkAb_map_of_isIso_pullbackAb' jW x hsub
    ((DerivedCategory.homologyFunctor _ n).map ((derivedExtensionByZeroAdj jW).counit.app N))

/-- **`j_! j^{-1} N` is the extension by zero of `L` along an open `U ⊆ W`**, when `j^{-1} N`
restricts to `L` on `U` and the stalks of `N` vanish at the points of `W` outside `U`. -/
theorem isExtensionByZero_extensionByZero_pullback {U : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]
    (k : U ⟶ W) (hk : k ≫ jW = jU) (N : smallEtaleDerivedCategory X) (L : smallEtaleDerivedCategory U)
    (hiso : Nonempty ((smallEtaleDerivedPullbackAb jU).obj N ≅ L))
    (hz : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (CommRingCat.of Ω) ⟶ X),
      (∀ p, x.base p ∉ Set.range jU.base) → (∃ p, x.base p ∈ Set.range jW.base) →
        Limits.IsZero ((smallEtaleDerivedStalkAb x).obj N)) :
    IsExtensionByZero jU ((derivedExtensionByZeroAb jW).obj ((smallEtaleDerivedPullbackAb jW).obj N)) L := by
  subst hk
  haveI : IsOpenImmersion k := IsOpenImmersion.of_comp k jW
  refine ⟨?_, ?_⟩
  · obtain ⟨e⟩ := hiso
    let c := smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso k jW)
    exact ⟨(c.symm.app _) ≪≫ (smallEtaleDerivedPullbackAb k).mapIso
      ((derivedExtensionByZeroRestrictionIso jW).app _) ≪≫ (c.app N) ≪≫ e⟩
  · intro Ω _ _ x hx
    by_cases hW : ∃ p, x.base p ∈ Set.range jW.base
    · have hN := hz x hx hW
      have : IsIso ((smallEtaleDerivedStalkAb x).map ((derivedExtensionByZeroAdj jW).counit.app N)) := by
        refine isIso_derivedStalk_counit_of_range jW x ?_ N
        obtain ⟨p, hp⟩ := hW
        intro q
        have : q = p := Subsingleton.elim _ _
        exact this ▸ hp
      exact hN.of_iso (asIso ((smallEtaleDerivedStalkAb x).map ((derivedExtensionByZeroAdj jW).counit.app N)))
    · push Not at hW
      exact (isExtensionByZero_derivedExtensionByZeroAb jW _).stalk_zero x hW

end Stalk

end ChowlaDraft.Pencil
