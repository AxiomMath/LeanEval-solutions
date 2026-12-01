module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Defs

set_option maxSynthPendingDepth 3

/-!
# Homogeneity of `symTrace`

`h_k(c a, c² q) = c^k h_k(a, q)`: used to rescale the Eichler–Selberg sum for `T_{q/p²}`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- **Node M-h.** `symTrace k (c a) (c² q) = c^k symTrace k a q`. -/
theorem symTrace_mul_sq (k : ℕ) (c a q : ℤ) :
    symTrace k (c * a) (c ^ 2 * q) = c ^ k * symTrace k a q := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [symTrace]
    | 1, _ => simp [symTrace]
    | (k + 2), ih =>
      simp only [symTrace]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

end RamanujanPetersson
