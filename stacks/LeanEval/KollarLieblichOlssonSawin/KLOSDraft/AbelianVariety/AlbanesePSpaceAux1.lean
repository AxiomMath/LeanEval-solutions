module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Combinatorics.Quiver.ReflQuiver

set_option maxSynthPendingDepth 3

/-!
# Isomorphism of `f.app U` from a basis

If `f.app W` is an isomorphism for all `W` in a basis of opens of the target, then `f.app U` is an
isomorphism for every open `U` of the target (a morphism of sheaves which is an isomorphism on a
basis is an isomorphism; proved through stalks).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.AV

theorem isIso_app_of_isBasis {X Y : Scheme.{u}} (f : X ⟶ Y) {B : Set Y.Opens}
    (hB : Opens.IsBasis B) (h : ∀ W ∈ B, IsIso (f.app W)) (U : Y.Opens) : IsIso (f.app U) := by
  let φ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward _ f.base).obj X.sheaf := ⟨f.c⟩
  have key : ∀ x : Y, IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map φ.1) := by
    intro x
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis hB (fun W hW => ?_) x, ?_⟩
    · have := h W hW
      exact ((ConcreteCategory.isIso_iff_bijective (f.app W)).mp this).1
    · intro t
      obtain ⟨W, hxW, hW, s, rfl⟩ :=
        TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB
          (((TopCat.Sheaf.pushforward _ f.base).obj X.sheaf).1) x t
      have := h W hW
      obtain ⟨s', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (f.app W)).mp this).2 s
      exact ⟨Y.presheaf.germ W x hxW s',
        TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW φ.1 s'⟩
  exact TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso φ U

end KLOS.AV

end
