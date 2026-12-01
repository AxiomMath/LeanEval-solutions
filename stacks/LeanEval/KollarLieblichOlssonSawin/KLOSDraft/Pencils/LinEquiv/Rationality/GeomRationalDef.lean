module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing

set_option maxSynthPendingDepth 3

/-!
# Geometric rationality of a function field

`IsGeomRational F`: after base change to an algebraically closed field `E ⊇ k`, the function field
`F` becomes purely transcendental (`Frac (E ⊗ F) ≅ E(s)`); i.e. the parameter curve has genus `0`.
(Split out of `Conic.lean` so that the proofs it needs can import it without cycles.)
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v w

namespace KLOS

/-- Geometric rationality of a function field `F ⊂ K` over `k`: some (equivalently every) algebraically closed extension
`E` of `k` makes `F` rational: `Frac (E ⊗ₖ F) ≃ E(s)`. -/
def IsGeomRational {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) : Prop :=
  ∃ (E : Type w) (_ : Field E) (_ : Algebra k E) (_ : IsAlgClosed E) (_ : IsDomain (E ⊗[k] F)),
    Nonempty (FractionRing (E ⊗[k] F) ≃ₐ[E] RatFunc E)

end KLOS

end
