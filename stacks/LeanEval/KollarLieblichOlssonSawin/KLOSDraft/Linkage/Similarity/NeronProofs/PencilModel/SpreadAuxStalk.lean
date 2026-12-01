module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.RegularLocalRing.Defs

set_option maxSynthPendingDepth 3

/-!
# Stalk maps of a morphism that is an isomorphism over an open
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Lsim

theorem isIso_stalkMap_of_restrict_iso_aux {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
    (g' : (g ⁻¹ᵁ U).toScheme ⟶ U.toScheme) [IsIso g'] (hcomm : (g ⁻¹ᵁ U).ι ≫ g = g' ≫ U.ι)
    (w'' : (g ⁻¹ᵁ U).toScheme) : IsIso (g.stalkMap ((g ⁻¹ᵁ U).ι.base w'')) := by
  have e1 : IsIso (U.ι.stalkMap (g'.base w'')) := inferInstance
  have e2 : IsIso (g'.stalkMap w'') := inferInstance
  have e3 : IsIso ((g ⁻¹ᵁ U).ι.stalkMap w'') := inferInstance
  have h1 : IsIso (((g ⁻¹ᵁ U).ι ≫ g).stalkMap w'') := by
    rw [hcomm, Scheme.Hom.stalkMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ e1 e2
  rw [Scheme.Hom.stalkMap_comp] at h1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ e3 h1

theorem isIso_stalkMap_of_restrict_iso {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
    (g' : (g ⁻¹ᵁ U).toScheme ⟶ U.toScheme) [IsIso g'] (hcomm : (g ⁻¹ᵁ U).ι ≫ g = g' ≫ U.ι)
    (w : X) (hw : g.base w ∈ U) : IsIso (g.stalkMap w) :=
  isIso_stalkMap_of_restrict_iso_aux g U g' hcomm ⟨w, hw⟩

/-- Regularity of the stalk transfers along a morphism whose stalk map is an isomorphism. -/
theorem isRegularLocalRing_stalk_of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    [IsIso (f.stalkMap x)] (h : IsRegularLocalRing (X.presheaf.stalk x)) :
    IsRegularLocalRing (Y.presheaf.stalk (f x)) :=
  IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.symm

/-- Regularity of the stalk of an open subscheme transfers to the ambient scheme. -/
theorem isRegularLocalRing_stalk_of_opens {X : Scheme.{u}} (V : X.Opens) (v : V.toScheme)
    (h : IsRegularLocalRing (V.toScheme.presheaf.stalk v)) :
    IsRegularLocalRing (X.presheaf.stalk (V.ι v)) :=
  isRegularLocalRing_stalk_of_isIso_stalkMap V.ι v h

end KLOS.Lsim

end
