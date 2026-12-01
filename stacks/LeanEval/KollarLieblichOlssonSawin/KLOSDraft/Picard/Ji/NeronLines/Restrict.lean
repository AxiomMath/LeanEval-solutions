module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.RestrictAux

set_option maxSynthPendingDepth 3

/-!
# Restricting a `SettingPn` family to an open of the base
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k] {U T : Scheme.{u}} {m : ℕ}

/-- Restricting a `SettingPn` family to a nonempty open of the base. -/
theorem SettingPn.restrict {j : U ⟶ Pn k m} {π : T ⟶ U} (h : SettingPn k m U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) (W : U.Opens) [Nonempty W] :
    SettingPn k m W (π ⁻¹ᵁ W) (W.ι ≫ j) (π ∣_ W) ∧
      ∀ x : (W : Scheme.{u}).picardGroup, IsOfFinAddOrder x := by
  have hF := h.fam.of_isPullback (isPullback_morphismRestrict π W).flip
  haveI := h.isOpenImmersion
  refine ⟨⟨inferInstance, inferInstance, ?_, hF.smooth, hF.projective, hF.connected⟩, ?_⟩
  · intro hs
    exact h.notSurjective (Function.Surjective.of_comp hs)
  · intro x
    obtain ⟨w, rfl⟩ := surjective_pullbackPicardHom_Pn (W.ι ≫ j) x
    rw [Stacks.SheafOfModules.pullbackPicardHom_comp_apply]
    obtain ⟨n, hn, hw⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero.mp
      (hPic (Stacks.SheafOfModules.pullbackPicardHom j w)))
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hw, map_zero]⟩

/-- The fibre of the restriction `π ∣_ W` at a point of `W` is the fibre of `π`. -/
theorem exists_fibre_restrict_iso {k : Type u} [Field k] (π : T ⟶ U) (W : U.Opens)
    (u' : Spec (CommRingCat.of k) ⟶ (W : Scheme.{u})) :
    ∃ e : fibre (π ∣_ W) u' ≅ fibre π (u' ≫ W.ι),
      e.hom ≫ fibreι π (u' ≫ W.ι) = fibreι (π ∣_ W) u' ≫ (π ⁻¹ᵁ W).ι :=
  exists_fibre_iso (isPullback_morphismRestrict π W).flip u'

end KLOS.Ji

end
