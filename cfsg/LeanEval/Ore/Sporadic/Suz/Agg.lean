module

public import Mathlib.Data.List.Range
public import Mathlib.Tactic.IntervalCases

/-!
# Aggregation of sharded Boolean kernel checks
-/

public section

namespace CFSG.LeanEval.Ore.SuzS

theorem all_range_of_forall {f : ℕ → Bool} {N : ℕ} (h : ∀ i, i < N → f i = true) :
    (List.range N).all f = true :=
  List.all_eq_true.2 fun i hi => h i (List.mem_range.1 hi)

theorem forall_of_shards {f : ℕ → Bool} {N : ℕ} (shards : List (List ℕ))
    (hs : ∀ s ∈ shards, s.all f = true) (hc : ∀ i, i < N → ∃ s ∈ shards, i ∈ s) :
    ∀ i, i < N → f i = true := by
  intro i hi
  obtain ⟨s, hsm, his⟩ := hc i hi
  exact List.all_eq_true.1 (hs s hsm) i his

end CFSG.LeanEval.Ore.SuzS
