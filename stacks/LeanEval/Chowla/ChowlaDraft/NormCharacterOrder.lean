module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.NormCharacterPullback

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Order of norm-pullback characters

The group homomorphism `mulCharNormPullbackHom` pulling multiplicative characters back along the norm, its injectivity, and the computation of the order of the pulled-back character (including for finite field norms).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Free A B]
variable {T : Type*} [CommRing T]

/-- Pullback along a finite free norm is a homomorphism of character groups. -/
def mulCharNormPullbackHom : MulChar A T →* MulChar B T where
  toFun := mulCharNormPullback A B
  map_one' := by
    apply MulChar.ext
    intro u
    simp only [mulCharNormPullback_apply, MulChar.one_apply u.isUnit,
      MulChar.one_apply (u.isUnit.map (Algebra.norm A))]
  map_mul' χ ψ := by
    apply MulChar.ext'
    intro x
    simp only [mulCharNormPullback_apply, MulChar.mul_apply]

/-- Surjectivity of the norm on units makes pullback injective on characters. -/
theorem mulCharNormPullback_injective
    (hN : Function.Surjective (Units.map (Algebra.norm A (S := B)))) :
    Function.Injective (mulCharNormPullback A B (T := T)) := by
  intro χ ψ h
  apply MulChar.ext
  intro u
  obtain ⟨v, hv⟩ := hN u
  have hv' : Algebra.norm A (v : B) = (u : A) := congrArg Units.val hv
  have he := congrArg (fun η : MulChar B T => η (v : B)) h
  simpa only [mulCharNormPullback_apply, hv'] using he

/-- Norm pullback never increases exact character order. -/
theorem orderOf_mulCharNormPullback_dvd (χ : MulChar A T) :
    orderOf (mulCharNormPullback A B χ) ∣ orderOf χ :=
  orderOf_map_dvd (mulCharNormPullbackHom A B) χ

/-- Unit-norm surjectivity preserves the exact order, including composite character orders. -/
theorem orderOf_mulCharNormPullback
    (hN : Function.Surjective (Units.map (Algebra.norm A (S := B)))) (χ : MulChar A T) :
    orderOf (mulCharNormPullback A B χ) = orderOf χ :=
  orderOf_injective (mulCharNormPullbackHom A B) (mulCharNormPullback_injective A B hN) χ

/-- For actual finite fields the required unit-norm surjectivity is unconditional. -/
theorem orderOf_finiteField_norm_pullback (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] (χ : MulChar F T) :
    orderOf (mulCharNormPullback F E χ) = orderOf χ :=
  orderOf_mulCharNormPullback F E (FiniteField.unitsMap_norm_surjective F E) χ

end
end ChowlaAndTwinPrimeOverFqT
