module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef

set_option maxSynthPendingDepth 3

/-!
# Descent cluster: definitions (see `blueprint/B-descent.md`)

* `IsHilbertSet H`: `H ⊆ k` contains a Fried–Jarden Hilbert set
  `H_k(f₁,…,f_m; g) = {a | g(a) ≠ 0 ∧ f_i(a, X) irreducible}` for separable irreducible
  `f_i(T, X) ∈ k[T][X]` of positive `X`-degree and `0 ≠ g ∈ k[T]`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

/-- `H` contains a Hilbert set (Fried–Jarden §12.1). -/
def IsHilbertSet {k : Type*} [Field k] (H : Set k) : Prop :=
  ∃ (m : ℕ) (f : Fin m → (Polynomial k)[X]) (g : Polynomial k), g ≠ 0 ∧
    (∀ i, Irreducible (f i) ∧ 0 < (f i).natDegree ∧
      ((f i).map (algebraMap (Polynomial k) (RatFunc k))).Separable) ∧
    {a : k | g.eval a ≠ 0 ∧ ∀ i, Irreducible ((f i).map (Polynomial.evalRingHom a))} ⊆ H

end KLOS.Descent

end
