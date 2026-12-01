module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible

set_option maxSynthPendingDepth 3

/-!
# Stalkwise compatibility of `g : U → Γ` with a ring map `ρ`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.Pencil.ParamCurve

variable {X Γ : Scheme.{u}}

theorem stalkMap_eq_of_spec_eq' (U : X.Opens) (g : U.toScheme ⟶ Γ) (w : U.toScheme)
    (hx : U.ι w ∈ U)
    (ρ : Γ.presheaf.stalk (g w) ⟶ X.presheaf.stalk (U.ι w))
    (h : U.fromSpecStalkOfMem (U.ι w) hx ≫ g = Spec.map ρ ≫ Γ.fromSpecStalk (g w))
    (a : Γ.presheaf.stalk (g w)) :
    (U.ι.stalkMap w).hom (ρ.hom a) = (g.stalkMap w).hom a := by
  haveI : IsIso (U.ι.stalkMap w) := inferInstance
  have h1 : U.fromSpecStalkOfMem (U.ι w) hx =
      Spec.map (inv (U.ι.stalkMap w)) ≫ U.toScheme.fromSpecStalk w := by
    rw [← cancel_mono U.ι, Scheme.Opens.fromSpecStalkOfMem_ι, Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk U.ι (x := w), ← Category.assoc, ← Spec.map_comp,
      IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  have h2 : Spec.map (g.stalkMap w ≫ inv (U.ι.stalkMap w)) ≫ Γ.fromSpecStalk (g w) =
      Spec.map ρ ≫ Γ.fromSpecStalk (g w) := by
    rw [← h, h1, Category.assoc, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk g (x := w)]
  have h3 := Spec.map_injective ((cancel_mono _).1 h2)
  have h4 : ρ = g.stalkMap w ≫ inv (U.ι.stalkMap w) := h3.symm
  rw [h4]
  simp

end KLOS.Pencil.ParamCurve

end
