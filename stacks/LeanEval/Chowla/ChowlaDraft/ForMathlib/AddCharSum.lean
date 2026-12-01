module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Additive characters turn finite sums into products
-/

@[expose] public section

namespace AddChar

variable {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]

/-- An additive character turns finite sums into products.
TODO(upstream): general, missing from Mathlib. -/
theorem map_sum_eq_prod (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, map_add_eq_mul, ih]

end AddChar
