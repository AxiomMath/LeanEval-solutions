module

public import LeanEval.Ore.Sporadic.B.P5A.AutMap

/-!
# `C_Q(t) →* Aut E`: surjective with kernel `⟨t⟩`
-/

@[expose] public section

namespace CFSG.LeanEval.Ore

open Subgroup

variable {Q : Type*} [Group Q] [Finite Q]

theorem mem_normalizer_of_closed {E : Subgroup Q} {g : Q} (h : ∀ x ∈ E, g * x * g⁻¹ ∈ E)
    (h' : ∀ x ∈ E, g⁻¹ * x * g ∈ E) : g ∈ normalizer (E : Set Q) := by
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx; exact h x hx
  · intro hx
    have := h' _ hx
    simpa [mul_assoc] using this

theorem le_normalizer_self (E : Subgroup Q) : E ≤ normalizer (E : Set Q) := fun e he =>
  mem_normalizer_of_closed (fun x hx => mul_mem (mul_mem he hx) (inv_mem he))
    (fun x hx => mul_mem (mul_mem (inv_mem he) hx) he)

theorem mem_normalizer_of_commute {E : Subgroup Q} {g : Q} (h : ∀ x ∈ E, g * x = x * g) :
    g ∈ normalizer (E : Set Q) :=
  mem_normalizer_of_closed (fun x hx => by rw [h x hx, mul_inv_cancel_right]; exact hx)
    (fun x hx => by rw [mul_assoc, ← h x hx, inv_mul_cancel_left]; exact hx)

end CFSG.LeanEval.Ore
