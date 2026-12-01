module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZeroBase
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedStalkConservativity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.StalkwiseCriterion

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Uniqueness of extension by zero

Moved out of `CoordSquareRetract.lean` so that `ULA.lean` can use it.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

section Uniqueness

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- `j_! ⊣ j^{-1}` on abelian sheaves, with `j^{-1}` the pullback functor `smallEtalePullbackAb`. -/
def extensionByZeroPullbackAdj : extensionByZero.{u, 0} j ⊣ smallEtalePullbackAb j :=
  (extensionByZeroAdj.{u, 0} j).ofNatIsoRight
    ((smallEtalePullbackAbIsoInverseImage j) ≪≫ etaleAbelianInverseImageRestrictionIso.{u, 0} j).symm

/-- The derived adjunction `j_! ⊣ j^{-1}` on `D(-_ét)`. -/
def derivedExtensionByZeroAdj :
    derivedExtensionByZeroAb j ⊣ smallEtaleDerivedPullbackAb j :=
  Adjunction.mapDerivedCategory (extensionByZeroPullbackAdj j)

/-- The unit of the derived adjunction `j_! ⊣ j^{-1}` is an isomorphism, i.e. `j^{-1} j_! ≅ id` for an open immersion `j`. -/
theorem isIso_derivedExtensionByZeroAdj_unit : IsIso (derivedExtensionByZeroAdj j).unit :=
  (derivedExtensionByZeroAdj j).isIso_unit_of_iso (derivedExtensionByZeroRestrictionIso j)

/-- A morphism of abelian sheaves whose inverse image along an open immersion `p` is invertible
is invertible on the stalk at every geometric point factoring through `p`. -/
theorem isIso_smallEtaleStalkAb_map_of_isIso_pullbackAb {W Y : Scheme.{u}} (p : W ⟶ Y)
    [IsOpenImmersion p] (x : GeometricPoint Y) (hx : Set.range x.hom ⊆ Set.range p)
    {F G : Sheaf Y.smallEtaleTopology Ab.{u + 1}} (φ : F ⟶ G)
    [IsIso ((smallEtalePullbackAb p).map φ)] : IsIso ((smallEtaleStalkAb x.hom).map φ) := by
  have hst := (NatIso.isIso_map_iff (smallEtalePullbackStalkAbIso p
    (IsOpenImmersion.lift p x.hom hx)) φ).1
    (inferInstanceAs (IsIso ((smallEtaleStalkAb _).map ((smallEtalePullbackAb p).map φ))))
  rwa [IsOpenImmersion.lift_fac] at hst

/-- The counit of `j_! ⊣ j^{-1}` at an object with vanishing stalks off `j(U)` is an isomorphism. -/
theorem isIso_derivedExtensionByZeroAdj_counit_app {K : smallEtaleDerivedCategory X}
    (hK : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (CommRingCat.of Ω) ⟶ X),
      (∀ p, x.base p ∉ Set.range j.base) → Limits.IsZero ((smallEtaleDerivedStalkAb x).obj K)) :
    IsIso ((derivedExtensionByZeroAdj j).counit.app K) := by
  have hpull : IsIso ((smallEtaleDerivedPullbackAb j).map ((derivedExtensionByZeroAdj j).counit.app K)) := by
    have := isIso_derivedExtensionByZeroAdj_unit j
    exact isIso_of_hom_comp_eq_id _ ((derivedExtensionByZeroAdj j).right_triangle_components K)
  apply isIso_of_forall_isIso_smallEtaleDerivedStalkAb
  intro x
  by_cases hx : ∀ p, x.hom.base p ∉ Set.range j.base
  · exact Limits.IsZero.isIso
      ((isExtensionByZero_derivedExtensionByZeroAb j ((smallEtaleDerivedPullbackAb j).obj K)).stalk_zero
        x.hom hx) (hK x.hom hx) _
  · push Not at hx
    obtain ⟨p, hp⟩ := hx
    have hsub : Set.range x.hom ⊆ Set.range j := by
      rintro _ ⟨q, rfl⟩
      have : q = p := Subsingleton.elim _ _
      exact this ▸ hp
    rw [DerivedCategory.isIso_iff]
    intro n
    have := ((smallEtalePullbackAb j).isIso_homologyFunctor_map_mapDerivedCategory_map_iff
      ((derivedExtensionByZeroAdj j).counit.app K) n).1
      (Functor.map_isIso (DerivedCategory.homologyFunctor _ n)
        ((smallEtaleDerivedPullbackAb j).map ((derivedExtensionByZeroAdj j).counit.app K)))
    exact ((smallEtaleStalkAb x.hom).isIso_homologyFunctor_map_mapDerivedCategory_map_iff
      ((derivedExtensionByZeroAdj j).counit.app K) n).2 <|
      isIso_smallEtaleStalkAb_map_of_isIso_pullbackAb j x hsub
      ((DerivedCategory.homologyFunctor _ n).map ((derivedExtensionByZeroAdj j).counit.app K))

end Uniqueness

/-- **Uniqueness of extension by zero**: two objects satisfying `IsExtensionByZero j _ L` are isomorphic
(the cone of `j_! j^* K ⟶ K` has vanishing stalks everywhere; stalks at geometric points detect
isomorphisms in `D(X_ét)`). -/
theorem nonempty_iso_of_isExtensionByZero {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {K K' : smallEtaleDerivedCategory X} {L : smallEtaleDerivedCategory U}
    (hK : IsExtensionByZero j K L) (hK' : IsExtensionByZero j K' L) : Nonempty (K ≅ K') := by
  obtain ⟨e⟩ := hK.iso
  obtain ⟨e'⟩ := hK'.iso
  have := isIso_derivedExtensionByZeroAdj_counit_app j hK.stalk_zero
  have := isIso_derivedExtensionByZeroAdj_counit_app j hK'.stalk_zero
  exact ⟨(asIso ((derivedExtensionByZeroAdj j).counit.app K)).symm ≪≫
    (derivedExtensionByZeroAb j).mapIso (e ≪≫ e'.symm) ≪≫
    asIso ((derivedExtensionByZeroAdj j).counit.app K')⟩

end ChowlaDraft.Pencil

end
