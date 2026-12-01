module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Points

set_option maxSynthPendingDepth 3

/-!
# Transport `(k̄ ⊗_k A) ⊗_{k̄} Ω ≅ Ω ⊗_k A`
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Descent

section

variable {k : Type u} [Field k] (kbar Ω : Type u) [Field kbar] [Field Ω] [Algebra k kbar]
  [Algebra k Ω] [Algebra kbar Ω] [IsScalarTower k kbar Ω] (A : Type u) [CommRing A] [Algebra k A]

/-- `(k̄ ⊗_k A) ⊗_{k̄} Ω ≃ Ω ⊗_k A`. -/
def deltaEquiv : (kbar ⊗[k] A) ⊗[kbar] Ω ≃ₐ[kbar] Ω ⊗[k] A :=
  (Algebra.TensorProduct.comm kbar (kbar ⊗[k] A) Ω).trans
    ((Algebra.TensorProduct.cancelBaseChange k kbar Ω Ω A).restrictScalars kbar)

theorem deltaEquiv_tmul (κ : kbar) (a : A) (ω : Ω) :
    deltaEquiv kbar Ω A ((κ ⊗ₜ[k] a) ⊗ₜ[kbar] ω) = (κ • ω) ⊗ₜ[k] a := by
  simp [deltaEquiv]

end

end KLOS.Descent

end
