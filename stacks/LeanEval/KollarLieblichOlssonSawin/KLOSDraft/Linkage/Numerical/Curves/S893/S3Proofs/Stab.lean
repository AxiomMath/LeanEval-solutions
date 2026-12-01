module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

set_option maxSynthPendingDepth 3

/-!
# S3: stability of "finite étale over `U`" under shrinking `U`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.S893.S3

variable {X Y : Scheme.{u}} (π : Y ⟶ X)

theorem appTop_restrict
    (Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)
    (U : X.Opens) (h : Q (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom) : Q ((π ∣_ U).appTop).hom := by
  have step : Q ((π ∣_ U).appLE ⊤ ((π ∣_ U) ⁻¹ᵁ ⊤) le_rfl).hom := by
    rw [morphismRestrict_appLE]
    exact (Scheme.Hom.appLE_congr π _ (Scheme.Opens.ι_image_top U) (by simp)
      (fun f => Q f.hom)).2 h
  have := Scheme.Hom.app_eq_appLE (π ∣_ U) (U := ⊤)
  exact (congrArg (fun g => Q g.hom) this).mpr step

theorem restrict_prop (P : MorphismProperty Scheme.{u})
    (Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)
    [HasRingHomProperty P Q] (U : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (π ⁻¹ᵁ U))
    (h : Q (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom) : P (π ∣_ U) := by
  haveI : IsAffine U := hU
  haveI : IsAffine (π ⁻¹ᵁ U) := hV
  rw [HasRingHomProperty.iff_of_isAffine (P := P)]
  exact appTop_restrict π Q U h

/-- Finite étale over the affine `U` implies finite étale over every affine `D ≤ U`. -/
theorem shrink_fe (U : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (π ⁻¹ᵁ U))
    (hfin : (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Finite)
    (het : (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Etale)
    (D : X.Opens) (hD : IsAffineOpen D) (hDU : D ≤ U) :
    IsAffineOpen (π ⁻¹ᵁ D) ∧ (π.appLE D (π ⁻¹ᵁ D) le_rfl).hom.Finite ∧
      (π.appLE D (π ⁻¹ᵁ D) le_rfl).hom.Etale := by
  haveI : IsAffine U := hU
  haveI : IsAffine (π ⁻¹ᵁ U) := hV
  have hres : AlgebraicGeometry.IsFinite (π ∣_ U) := by
    refine (@HasAffineProperty.iff_of_isAffine _ _
      AlgebraicGeometry.IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
      _ _ (π ∣_ U) _).2 ⟨inferInstance, appTop_restrict π RingHom.Finite U hfin⟩
  have hresE : Etale (π ∣_ U) := restrict_prop π (@Etale) RingHom.Etale U hU hV het
  have e1 : U.ι ''ᵁ (U.ι ⁻¹ᵁ D) = D := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 hDU
  have hD' : IsAffineOpen (U.ι ⁻¹ᵁ D) := by
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, e1]; exact hD
  have hV' : IsAffineOpen ((π ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ D)) :=
    IsAffineHom.isAffine_preimage _ hD'
  have e2 : (π ⁻¹ᵁ U).ι ''ᵁ ((π ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ D)) = π ⁻¹ᵁ D := by
    rw [image_morphismRestrict_preimage, e1]
  refine ⟨?_, ?_, ?_⟩
  · rw [← e2]; exact hV'.image_of_isOpenImmersion _
  · have := IsFinite.finite_app (π ∣_ U) _ hD'
    rw [Scheme.Hom.app_eq_appLE, morphismRestrict_appLE] at this
    exact (Scheme.Hom.appLE_congr π _ e1 e2 (fun f => f.hom.Finite)).1 this
  · have := HasRingHomProperty.appLE (P := @Etale) (f := π ∣_ U) hresE ⟨_, hD'⟩ ⟨_, hV'⟩ le_rfl
    rw [morphismRestrict_appLE] at this
    exact (Scheme.Hom.appLE_congr π _ e1 e2 (fun f => f.hom.Etale)).1 this

end KLOS.S893.S3

end
