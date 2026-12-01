module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafInclusion

set_option maxSynthPendingDepth 3

/-!
# Smoothness of a closed subscheme, read on affine charts
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
universe u

namespace KLOS.Bertini.SmoothCI

theorem smooth_stableUnderCompositionWithLocalizationAwaySource :
    RingHom.StableUnderCompositionWithLocalizationAwaySource
      (fun {R S} [CommRing R] [CommRing S] f => RingHom.Smooth f) := by
  intro R S T _ _ _ _ r _ f hf
  have : RingHom.Smooth (algebraMap R S) := by
    have := RingHom.Smooth.holdsForLocalizationAway
    exact this S r
  exact RingHom.Smooth.comp (hg := hf) (hf := this)

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- On an affine open `W`, the ring map `Γ(Spec k, ⊤) → Γ(X, W) ⧸ I(W)`. -/
abbrev chartMap (g : X ⟶ Spec (.of k)) (I : X.IdealSheafData) (W : X.affineOpens) :
    Γ(Spec (.of k), ⊤) →+* Γ(X, W.1) ⧸ I.ideal W :=
  (Ideal.Quotient.mk (I.ideal W)).comp (g.appLE ⊤ W.1 le_top).hom

theorem chartMap_eq (g : X ⟶ Spec (.of k)) (I : X.IdealSheafData) (W : X.affineOpens) :
    (I.subschemeι ≫ g).appLE ⊤ (I.subschemeι ⁻¹ᵁ W.1) le_top =
      (g.appLE ⊤ W.1 le_top) ≫ I.subschemeι.app W.1 := by
  rw [Scheme.Hom.app_eq_appLE]
  exact (Scheme.Hom.appLE_comp_appLE I.subschemeι g ⊤ W.1 _ le_top le_rfl).symm

theorem appLE_eq_comp_chartMap (g : X ⟶ Spec (.of k)) (I : X.IdealSheafData) (W : X.affineOpens) :
    ((I.subschemeι ≫ g).appLE ⊤ (I.subschemeι ⁻¹ᵁ W.1) le_top).hom =
      ((I.subschemeObjIso W).symm.commRingCatIsoToRingEquiv.toRingHom).comp (chartMap g I W) := by
  rw [chartMap_eq]
  have h1 : (I.subschemeι.app W.1).hom =
      ((I.subschemeObjIso W).inv.hom).comp (Ideal.Quotient.mk (I.ideal W)) := by
    rw [← Stacks.ClosedImmersion.subschemeObjIso_hom_comp_subschemeι_app I W]
    ext x
    simp
  rw [CommRingCat.hom_comp, h1]
  rfl

theorem smooth_subschemeι_comp_of_charts (g : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    (h : ∀ x : X, ∃ W : X.affineOpens, x ∈ W.1 ∧ RingHom.Smooth (chartMap g I W)) :
    Smooth (I.subschemeι ≫ g) := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @Smooth)
    smooth_stableUnderCompositionWithLocalizationAwaySource]
  intro y
  obtain ⟨W, hyW, hW⟩ := h (I.subschemeι y)
  refine ⟨⟨⊤, isAffineOpen_top _⟩, ⟨I.subschemeι ⁻¹ᵁ W.1, W.2.preimage _⟩, hyW, le_top, ?_⟩
  rw [appLE_eq_comp_chartMap]
  exact RingHom.Smooth.propertyIsLocal.respectsIso.1 _ _ hW

theorem smooth_chartMap_of_smooth (g : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    (h : Smooth (I.subschemeι ≫ g)) (W : X.affineOpens) : RingHom.Smooth (chartMap g I W) := by
  have h1 := HasRingHomProperty.appLE @Smooth (I.subschemeι ≫ g) h ⟨⊤, isAffineOpen_top _⟩
    ⟨I.subschemeι ⁻¹ᵁ W.1, W.2.preimage _⟩ le_top
  rw [appLE_eq_comp_chartMap] at h1
  let e := (I.subschemeObjIso W).symm.commRingCatIsoToRingEquiv
  have h2 := RingHom.Smooth.propertyIsLocal.respectsIso.1 _ e.symm h1
  have h3 : e.symm.toRingHom.comp (e.toRingHom.comp (chartMap g I W)) = chartMap g I W := by
    ext x
    exact e.symm_apply_apply _
  rw [h3] at h2
  exact h2

end KLOS.Bertini.SmoothCI

end
