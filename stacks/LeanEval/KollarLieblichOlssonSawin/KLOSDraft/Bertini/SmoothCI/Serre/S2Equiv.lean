module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Serre

set_option maxSynthPendingDepth 3

/-!
# Arithmetic of the Serre `S₂` criterion

An order-theoretic lemma in `WithBot ℕ∞` relating the pointwise conditions "`1 ≤ d → 1 ≤ δ` and
`2 ≤ d → 2 ≤ δ`" to the single inequality `min 2 d ≤ δ`; used in the equivalence of formulations of
Serre's condition `S₂` in the smooth complete intersection part of the Bertini chain.

## Main results
* `KLOS.Bertini.SerreAux.s2_aux` : the equivalence of the two formulations.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
universe u

namespace KLOS.Bertini.SerreAux

theorem s2_aux (d : WithBot ℕ∞) (δ : ℕ∞) :
    ((((1 : ℕ) : WithBot ℕ∞) ≤ d → 1 ≤ δ ∧ (((2 : ℕ) : WithBot ℕ∞) ≤ d → 2 ≤ δ))) ↔
      min ((2 : ℕ) : WithBot ℕ∞) d ≤ (δ : WithBot ℕ∞) := by
  have key : ∀ d δ : ℕ∞, ((1 ≤ d → 1 ≤ δ ∧ (2 ≤ d → 2 ≤ δ)) ↔ min 2 d ≤ δ) := by
    intro d δ
    induction d using ENat.recTopCoe <;> induction δ using ENat.recTopCoe <;> simp <;> omega
  induction d with
  | bot => simp
  | coe d =>
    have := key d δ
    have e1 : ((1 : ℕ) : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := rfl
    have e2 : ((2 : ℕ) : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := rfl
    rw [e1, e2, ← WithBot.coe_min]
    simpa only [WithBot.coe_le_coe] using this

end KLOS.Bertini.SerreAux

end
