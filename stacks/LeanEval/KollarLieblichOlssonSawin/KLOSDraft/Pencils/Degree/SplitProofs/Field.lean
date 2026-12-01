module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs

set_option maxSynthPendingDepth 3

/-!
# Compatibility of `fieldHom` with germs
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

theorem fieldHom_germToFunctionField {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
    (h : π (genericPoint Y) = genericPoint X) (U : X.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U)] (a : Γ(X, U)) :
    fieldHom π h (X.germToFunctionField U a) = Y.germToFunctionField (π ⁻¹ᵁ U) (π.app U a) := by
  have hx : π (genericPoint Y) ∈ U := by
    rw [h]; exact (genericPoint_spec X).mem_open_set_iff U.isOpen |>.2 (by simpa using ‹Nonempty U›)
  unfold fieldHom Scheme.germToFunctionField
  have := Scheme.Hom.germ_stalkMap_apply π U (genericPoint Y) hx a
  rw [← this]
  simp only [RingHom.comp_apply]
  congr 1
  have key : ∀ (p : X) (hp : p = genericPoint X) (hp' : p ∈ U) (hq : genericPoint X ∈ U) (e : Inseparable (genericPoint X) p),
      (X.presheaf.stalkCongr e).hom.hom (X.presheaf.germ U (genericPoint X) hq a) = X.presheaf.germ U p hp' a := by
    intro p hp hp' hq e
    subst hp
    simp
  exact key _ h.symm.symm hx _ _
theorem nonempty_preimage_of_dominant {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
    (h : π (genericPoint Y) = genericPoint X) (U : X.Opens) (hne : (U : Set X).Nonempty) :
    Nonempty (π ⁻¹ᵁ U) := by
  have : genericPoint X ∈ (U : Set X) :=
    (genericPoint_spec X).mem_open_set_iff U.isOpen |>.2 (by simpa using hne)
  exact ⟨⟨genericPoint Y, by simpa [h] using this⟩⟩

theorem fieldHom_injective {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
    (h : π (genericPoint Y) = genericPoint X) : Function.Injective (fieldHom π h) :=
  (fieldHom π h).injective

end KLOS

end
