module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerAffineCoordinates

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Embedding of the Kummer affine algebra into the cover

The localized coefficient ring embeds in `k(X)` and the affine coordinate algebra embeds injectively in the Kummer function field `KummerCover D`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
noncomputable section

private theorem monicRootMap_injective {R S : Type*} [CommRing R] [CommRing S]
    (i : R →+* S) (hi : Function.Injective i) (f : R[X]) (hf : f.Monic)
    (g : S[X]) (hg : g=f.map i) (hd : g ∣ f.map i) :
    Function.Injective (AdjoinRoot.map i f g hd) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm ?_ bot_le
  intro z hz
  obtain ⟨r,rfl⟩ := AdjoinRoot.mk_surjective z
  change AdjoinRoot.map i f g hd (AdjoinRoot.mk f r)=0 at hz
  rw [AdjoinRoot.map,AdjoinRoot.lift_mk,←Polynomial.eval₂_map,
    ←AdjoinRoot.algebraMap_eq,←aeval_def,AdjoinRoot.aeval_eq] at hz
  change AdjoinRoot.mk f r=0
  rw [AdjoinRoot.mk_eq_zero] at hz ⊢
  rw [hg] at hz
  exact (Polynomial.map_dvd_map i hi hf).mp hz

variable {k ι : Type*} [Field k] [Fintype ι] (D : KummerCoverData k ι)

/-- The polynomial right-hand side is nonzero. -/
theorem kummer_rhsPolynomial_ne_zero : D.rhsPolynomial ≠ 0 := by
  intro h
  apply D.rhs_ne_zero
  simp [KummerCoverData.rhs, h]

/-- The actual localization embeds in the rational function field. -/
theorem kummerAffineBaseToRatFunc_injective : Function.Injective (kummerAffineBaseToRatFunc D) := by
  have hbase : Function.Injective (algebraMap k[X] (KummerAffineBase D)) :=
    IsLocalization.injective (KummerAffineBase D)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (kummer_rhsPolynomial_ne_zero D)))
  change Function.Injective (IsLocalization.lift _)
  apply (IsLocalization.lift_injective_iff _).mpr
  intro f g
  exact hbase.eq_iff.trans (IsFractionRing.injective k[X] (RatFunc k)).eq_iff.symm

/-- The embedding sends the localized `x` to `X`. -/
@[simp] theorem kummerAffineBaseToRatFunc_X :
    kummerAffineBaseToRatFunc D (kummerAffineBaseX D) = RatFunc.X := by
  simp [kummerAffineBaseToRatFunc,kummerAffineBaseX,IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]

/-- The embedding sends the localized right-hand side to `rhs`. -/
@[simp] theorem kummerAffineBaseToRatFunc_RHS :
    kummerAffineBaseToRatFunc D (kummerAffineBaseRHS D) = D.rhs := by
  simp [kummerAffineBaseToRatFunc,kummerAffineBaseRHS,IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq,KummerCoverData.rhs]

/-- The affine defining polynomial maps to the literal defining polynomial of the cover field. -/
theorem map_kummerAffinePolynomial :
    (X^D.m-C (kummerAffineBaseRHS D)).map
      (kummerAffineBaseToRatFunc D : KummerAffineBase D →+* RatFunc k) = D.polynomial := by
  simp [KummerCoverData.polynomial]

/-- The canonical map from actual affine coordinates into the actual Kummer function field. -/
def kummerAffineToCover : KummerAffineCoordinate D →ₐ[k] KummerCover D :=
  AdjoinRoot.mapAlgHom (kummerAffineBaseToRatFunc D)
    (X^D.m-C (kummerAffineBaseRHS D)) D.polynomial (by rw [map_kummerAffinePolynomial])

/-- Monicity and coefficient injectivity make the canonical coordinate map injective. -/
theorem kummerAffineToCover_injective : Function.Injective (kummerAffineToCover D) :=
  monicRootMap_injective (kummerAffineBaseToRatFunc D : KummerAffineBase D →+* RatFunc k)
    (kummerAffineBaseToRatFunc_injective D) _ (monic_X_pow_sub_C _ D.m_pos.ne') _
    (map_kummerAffinePolynomial D).symm (by rw [map_kummerAffinePolynomial])

/-- The embedding into the cover sends `x` to `X`. -/
@[simp] theorem kummerAffineToCover_X :
    kummerAffineToCover D (kummerAffineX D) =
      algebraMap (RatFunc k) (KummerCover D) RatFunc.X := by
  change AdjoinRoot.map _ _ _ (by rw [map_kummerAffinePolynomial])
    (AdjoinRoot.of _ (kummerAffineBaseX D)) = _
  rw [AdjoinRoot.map_of]
  congr 1
  exact kummerAffineBaseToRatFunc_X D

/-- The embedding into the cover sends `y` to the Kummer root. -/
@[simp] theorem kummerAffineToCover_Y : kummerAffineToCover D (kummerAffineY D) = D.root :=
  AdjoinRoot.map_root _ _ _ (by rw [map_kummerAffinePolynomial])

/-- The actual coordinate algebra is a domain because it embeds in the actual cover field. -/
instance kummerAffineCoordinateIsDomain : IsDomain (KummerAffineCoordinate D) :=
  Function.Injective.isDomain (kummerAffineToCover D) (kummerAffineToCover_injective D)

end
end ChowlaAndTwinPrimeOverFqT
