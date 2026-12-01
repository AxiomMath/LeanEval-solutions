module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KloostermanAffineAlgebra
public import LeanEval.Chowla.ChowlaDraft.KloostermanCover

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Embedding of the Kloosterman affine algebra into the cover

The coordinate ring of the punctured affine line maps injectively to `k(X)`, and the Kloosterman affine algebra embeds in the Artin–Schreier function field cover; it is a domain.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
noncomputable section

/-- A monic root quotient embeds under an injective coefficient map. -/
theorem adjoinRoot_map_injective_of_monic {R S : Type*} [CommRing R] [CommRing S]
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

variable (k : Type*) [Field k]

/-- The canonical coefficient map from the unit line to its rational function field. -/
def unitAffineToRatFunc : UnitAffineBase k →ₐ[k] RatFunc k :=
  IsLocalization.Away.liftAlgHom (X : k[X])
    (f := IsScalarTower.toAlgHom k k[X] (RatFunc k)) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using (IsFractionRing.injective k[X] (RatFunc k)).ne X_ne_zero)

/-- The embedding sends `x` to `X`. -/
@[simp] theorem unitAffineToRatFunc_X :
    unitAffineToRatFunc k (unitAffineX k)=RatFunc.X := by
  simp [unitAffineToRatFunc,unitAffineX,IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]

/-- The embedding sends `1/x` to `X⁻¹`. -/
@[simp] theorem unitAffineToRatFunc_invX :
    unitAffineToRatFunc k (unitAffineInvX k)=(RatFunc.X : RatFunc k)⁻¹ := by
  have h := congrArg (unitAffineToRatFunc k)
    (IsLocalization.Away.mul_invSelf (S := UnitAffineBase k) (X : k[X]))
  change unitAffineToRatFunc k (unitAffineX k * unitAffineInvX k) = _ at h
  rw [map_mul,map_one,unitAffineToRatFunc_X] at h
  apply mul_left_cancel₀ RatFunc.X_ne_zero
  rw [h,mul_inv_cancel₀ RatFunc.X_ne_zero]

/-- The embedding sends the Kloosterman right-hand side to `aX + b/X + c`. -/
@[simp] theorem unitAffineToRatFunc_RHS (a b c : k) :
    unitAffineToRatFunc k (unitAffineRHS k a b c)=kloostermanTwistRatFunc a b c := by
  simp [unitAffineRHS,kloostermanTwistRatFunc,kloostermanRatFunc,div_eq_mul_inv]

/-- The canonical unit-line coefficient map is injective. -/
theorem unitAffineToRatFunc_injective : Function.Injective (unitAffineToRatFunc k) := by
  have hbase : Function.Injective (algebraMap k[X] (UnitAffineBase k)) :=
    IsLocalization.injective (UnitAffineBase k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero))
  change Function.Injective (IsLocalization.lift _)
  apply (IsLocalization.lift_injective_iff _).mpr
  intro f g
  exact hbase.eq_iff.trans (IsFractionRing.injective k[X] (RatFunc k)).eq_iff.symm

/-- The actual affine polynomial maps to the defining polynomial of the actual function field. -/
theorem map_unitAffineASPolynomial (p : ℕ) (a b c : k) :
    (affineASPolynomial (UnitAffineBase k) p (unitAffineRHS k a b c)).map
      (unitAffineToRatFunc k : UnitAffineBase k →+* RatFunc k) =
    artinSchreierPolynomial p (kloostermanTwistRatFunc a b c) := by
  simp [affineASPolynomial,artinSchreierPolynomial]

/-- The actual coordinate algebra maps canonically into the actual Artin–Schreier cover. -/
def kloostermanAffineToCover (p : ℕ) (a b c : k) :
    KloostermanAffineAlgebra k p a b c →ₐ[k] KloostermanCover p a b c :=
  AdjoinRoot.mapAlgHom (unitAffineToRatFunc k)
    (affineASPolynomial (UnitAffineBase k) p (unitAffineRHS k a b c))
    (artinSchreierPolynomial p (kloostermanTwistRatFunc a b c))
    (by rw [map_unitAffineASPolynomial])

/-- This map of actual coordinate rings is injective. -/
theorem kloostermanAffineToCover_injective {p : ℕ} (hp : 1< p) (a b c : k) :
    Function.Injective (kloostermanAffineToCover k p a b c) :=
  adjoinRoot_map_injective_of_monic (unitAffineToRatFunc k : UnitAffineBase k →+* RatFunc k)
    (unitAffineToRatFunc_injective k) _ (affineASPolynomial_monic _ hp _) _
    (map_unitAffineASPolynomial k p a b c).symm (by rw [map_unitAffineASPolynomial])

/-- The affine x-coordinate maps to the actual function-field x-coordinate. -/
@[simp] theorem kloostermanAffineToCover_X (p : ℕ) (a b c : k) :
    kloostermanAffineToCover k p a b c (kloostermanAffineX k p a b c) =
      algebraMap (RatFunc k) (KloostermanCover p a b c) RatFunc.X := by
  change AdjoinRoot.map _ _ _ (by rw [map_unitAffineASPolynomial])
    (AdjoinRoot.of _ (unitAffineX k)) = _
  rw [AdjoinRoot.map_of]
  congr 1
  exact unitAffineToRatFunc_X k

/-- The affine y-coordinate maps to the distinguished root of the actual cover. -/
@[simp] theorem kloostermanAffineToCover_Y (p : ℕ) (a b c : k) :
    kloostermanAffineToCover k p a b c (kloostermanAffineY k p a b c) =
      kloostermanCoverRoot p a b c :=
  AdjoinRoot.map_root _ _ _ (by rw [map_unitAffineASPolynomial])

/-- The actual affine coordinate ring is a domain, as it embeds in the actual cover field. -/
instance kloostermanAffineAlgebraIsDomain (p : ℕ) [Fact p.Prime] [CharP k p]
    (a b c : k) [NeZero a] : IsDomain (KloostermanAffineAlgebra k p a b c) :=
  Function.Injective.isDomain (kloostermanAffineToCover k p a b c)
    (kloostermanAffineToCover_injective k (Fact.out : p.Prime).one_lt a b c)

end
end ChowlaAndTwinPrimeOverFqT
