module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Algebra

set_option maxSynthPendingDepth 3

/-!
# Iterated localisation (ring part of `away_away`)

For `0 ≠ g ∈ R` and `0 ≠ g' ∈ R_g` we find `r ∈ R` nonzero with `(R_g)_{g'} ≃ₐ[k] R_{g r}`.
-/

@[expose] public noncomputable section

namespace KLOS.Descent

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [IsDomain R] [Algebra k R]

theorem away_away_ring (g : R) (g' : Localization.Away g) (hg' : g' ≠ 0) :
    ∃ (r : R) (_ : r ≠ 0) (ε : Localization.Away (g * r) ≃ₐ[k] Localization.Away g')
      (ρ : Localization.Away g →ₐ[k] Localization.Away (g * r)),
      (∀ x : R, ε (algebraMap R _ x) = algebraMap R _ x) ∧
      (∀ x : R, ρ (algebraMap R _ x) = algebraMap R _ x) ∧
      ε.toAlgHom.comp ρ = IsScalarTower.toAlgHom k (Localization.Away g) (Localization.Away g') := by
  obtain ⟨⟨r, _, m, rfl⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) g'
  have hu : IsUnit (algebraMap R (Localization.Away g) (g ^ m)) :=
    by rw [map_pow]; exact IsLocalization.Away.algebraMap_pow_isUnit g m
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hr
    exact hg' ((hu.mul_left_eq_zero).1 hr)
  have hass : Associated (algebraMap R (Localization.Away g) r) g' := by
    rw [← hr]
    exact (associated_mul_isUnit_left_iff hu).2 (Associated.refl _)
  haveI : IsLocalization.Away (g * r) (Localization.Away g') :=
    IsLocalization.Away.mul_of_associated g r g' hass
  have hgU : IsUnit ((IsScalarTower.toAlgHom k R (Localization.Away (g * r))) g) :=
    IsLocalization.Away.isUnit_of_dvd (g * r) (dvd_mul_right g r)
  let e : Localization.Away (g * r) ≃ₐ[R] Localization.Away g' :=
    IsLocalization.algEquiv (Submonoid.powers (g * r)) _ _
  let ρ : Localization.Away g →ₐ[k] Localization.Away (g * r) :=
    IsLocalization.Away.liftAlgHom (A := k) g hgU
  have hρ : ∀ x : R, ρ (algebraMap R _ x) = algebraMap R _ x := fun x =>
    IsLocalization.Away.lift_eq g hgU x
  refine ⟨r, hr0, e.restrictScalars k, ρ, fun x => e.commutes x, hρ, ?_⟩
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers g)
  ext x
  show (e.restrictScalars k) (ρ (algebraMap R _ x)) =
    algebraMap (Localization.Away g) (Localization.Away g') (algebraMap R _ x)
  rw [hρ x]
  exact (e.commutes x).trans (IsScalarTower.algebraMap_apply R (Localization.Away g)
    (Localization.Away g') x)

end KLOS.Descent

end
