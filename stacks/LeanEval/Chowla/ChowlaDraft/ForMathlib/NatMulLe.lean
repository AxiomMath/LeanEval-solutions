module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# A limit lemma for natural numbers

If `n * (r + 1) ≤ d * r + c` for all natural `r`, then `n ≤ d`.
-/

@[expose] public section

namespace Nat

/-- If `n * (r + 1) ≤ d * r + c` for all natural numbers `r`, then `n ≤ d`.
TODO(upstream): general, missing from Mathlib. -/
theorem le_of_forall_mul_add_one_le {n d c : ℕ} (h : ∀ r : ℕ, n * (r + 1) ≤ d * r + c) :
    n ≤ d := by
  by_contra hn
  have hn' : d + 1 ≤ n := by omega
  have := h c
  nlinarith [Nat.mul_le_mul_right (c + 1) hn']

end Nat
