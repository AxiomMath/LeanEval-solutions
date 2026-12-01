module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair

/-!
# `Fi24'`: splitting the subtree-emptiness check by children

Reduces `c.sub (r+1) i x = 0` (a search subtree with `r+1` further levels has no leaf) to the
per-child checks `okQ` (each child is pruned by `condK` or has an empty subtree).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

/-- one candidate child `t` of the node `x` at level `i`: either pruned by `condK` or its subtree
(`r` more levels) has no leaf. -/
@[expose] def okQ (c : Cfg 306936 6 (List PA)) (r i : ℕ) (x t : List PA) : Bool :=
  !c.condK i x t || Nat.beq (c.sub r (i + 1) (c.E.mc x t)) 0

/-- If every candidate child passes `okQ`, the subtree with `r+1` further levels is empty. -/
theorem sub_succ_zero (c : Cfg 306936 6 (List PA)) (r i : ℕ) (x : List PA)
    (h : ∀ t ∈ c.Ts i x, okQ c r i x t = true) : c.sub (r + 1) i x = 0 := by
  show ((c.Ts i x).map fun t =>
    if c.condK i x t then c.sub r (i + 1) (c.E.mc x t) else 0).sum = 0
  rw [List.sum_eq_zero_iff]
  intro n hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
  have := h t ht
  unfold okQ at this
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h1 | h1
  · simp [h1]
  · simp only [Nat.beq_eq] at h1
    simp [h1]

end CFSG.LeanEval.Ore.Fi24S
