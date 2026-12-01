module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option maxSynthPendingDepth 3

/-!
# From a regular sequence to a nonzerodivisor on the quotient
-/

@[expose] public noncomputable section

namespace KLOS.CoreProof.LocalFinrank

/-- If `τ ++ [g]` is a regular sequence on `R`, then `g` is a nonzerodivisor on `R ⧸ (τ)`. -/
theorem isSMulRegular_quotient_ofList {R : Type*} [CommRing R] (τ : List R) (g : R)
    (h : RingTheory.Sequence.IsRegular R (τ ++ [g])) :
    IsSMulRegular (R ⧸ Ideal.ofList τ) g := by
  have h1 := ((RingTheory.Sequence.isWeaklyRegular_append_iff R τ [g]).mp h.1).2
  have h2 := (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ g).mp h1
  let e : (R ⧸ (Ideal.ofList τ • ⊤ : Submodule R R)) ≃ₗ[R] (R ⧸ Ideal.ofList τ) :=
    Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top])
  intro a b hab
  apply e.symm.injective
  apply h2
  simpa [map_smul] using congrArg e.symm hab

end KLOS.CoreProof.LocalFinrank

end
