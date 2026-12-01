module

/-!
# Boolean range checks and their chunk gluing
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

/-- the Boolean `P` on `lo ≤ k < hi` -/
@[expose] def rangeOK (P : Nat → Bool) (lo hi : Nat) : Bool := (List.range' lo (hi - lo)).all P

/-- glue the chunks `[jL, min ((j+1)L, N))`, `j < q`, of a range of `N` points -/
theorem all_of_chunks (P : Nat → Bool) (L q N : Nat) (hN : N ≤ q * L) (hL : 0 < L)
    (h : ∀ j < q, rangeOK P (j * L) (min ((j + 1) * L) N) = true) : ∀ k < N, P k = true := by
  intro k hk
  have hj : k / L < q := by
    rw [Nat.div_lt_iff_lt_mul hL]; omega
  refine List.all_eq_true.1 (h (k / L) hj) k ?_
  rw [List.mem_range']
  have h1 : k / L * L ≤ k := Nat.div_mul_le_self k L
  have h2 : k < (k / L + 1) * L := by
    rw [Nat.add_mul]; have := Nat.lt_div_mul_add (a := k) hL; omega
  refine ⟨k - k / L * L, ?_, ?_⟩
  · omega
  · omega

end CFSG.LeanEval.Ore.Fi24S
