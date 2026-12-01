module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.KroneckerHurwitz.Forms

set_option maxSynthPendingDepth 3

/-!
# Kronecker–Hurwitz: the set `Ξ` of reduced forms with trace
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset

/-- Reduced forms `[a, b, c]` of discriminant `t² - 4N`, with `|t| ≤ 2N`. -/
def Xi (N : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ((Icc (-(2 * N : ℤ)) (2 * N)) ×ˢ BIG N).filter (fun z => Pred N z.1 z.2)

theorem sum_Xi (N : ℕ) :
    ∑ t ∈ Icc (-(2 * N : ℤ)) (2 * N), ∑ y ∈ (BIG N).filter (Pred N t),
        hurwitzWeight y.1 y.2.1 y.2.2 =
      ∑ z ∈ Xi N, hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 := by
  rw [Xi, sum_filter, sum_product]
  refine sum_congr rfl (fun t _ => ?_)
  rw [sum_filter]

theorem parity {a b c t : ℤ} {N : ℕ} (h : 4 * a * c - b ^ 2 = 4 * (N : ℤ) - t ^ 2) :
    (t + b) % 2 = 0 := by
  by_contra hne
  have h1 : Odd (t + b) := Int.odd_iff.2 (by omega)
  have h2 : Odd (t - b) := by
    have : t - b = (t + b) - 2 * b := by ring
    rw [this]; exact h1.sub_even (even_two_mul b)
  have h3 : Odd ((t + b) * (t - b)) := h1.mul h2
  have h4 : (t + b) * (t - b) = 4 * ((N : ℤ) - a * c) := by linear_combination h
  rw [h4] at h3
  obtain ⟨k, hk⟩ := h3
  omega

end RamanujanPetersson.KH
