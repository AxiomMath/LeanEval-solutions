module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Pullback of multiplicative characters along the norm

For a finite free algebra `B` over `A`, the character `χ ∘ Norm` of `B`, with its evaluation formula and a characterization of when it vanishes.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Free A B]

/-- For a finite free algebra, an element is a unit exactly when its norm is a unit. -/
theorem isUnit_norm_iff (x : B) : IsUnit (Algebra.norm A x) ↔ IsUnit x := by
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Algebra.lmul_isUnit_iff]

variable {T : Type*} [CommMonoidWithZero T]

/-- Pullback along a finite free norm preserves the zero extension at every nonunit. -/
def mulCharNormPullback (χ : MulChar A T) : MulChar B T where
  toMonoidHom := χ.toMonoidHom.comp (Algebra.norm A)
  map_nonunit' x hx := χ.map_nonunit (fun h => hx ((isUnit_norm_iff A B x).mp h))

/-- Evaluation formula: `(χ ∘ Norm)(x) = χ(Norm x)`. -/
@[simp] theorem mulCharNormPullback_apply (χ : MulChar A T) (x : B) :
    mulCharNormPullback A B χ x = χ (Algebra.norm A x) := rfl

/-- Norm pullback has exactly the nonunit locus as its zero set. -/
theorem mulCharNormPullback_eq_zero_iff [Nontrivial T] (χ : MulChar A T) (x : B) :
    mulCharNormPullback A B χ x = 0 ↔ ¬ IsUnit x := MulChar.apply_eq_zero_iff

end
end ChowlaAndTwinPrimeOverFqT
