module

public import LeanEval.Ore.Lie.PSU.Small.Cell11

/-!
# Cell lemma for `SU_{2m+1}` (S-P1, odd `n`)

Every `g ∈ U_{2m+1}(σ)` is conjugate by an element of `SU_{2m+1}(σ)` (lower unipotent, Heisenberg
type) to an element whose bottom-right `m × m` block is invertible.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}

theorem exists_trace_one (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x) :
    ∃ a : K, a + σ a = -1 := by
  by_cases h : ∃ t, t + σ t ≠ 0
  · obtain ⟨t, ht⟩ := h
    have hfix : σ (t + σ t) = t + σ t := by rw [map_add, hσ, add_comm]
    refine ⟨-t / (t + σ t), ?_⟩
    rw [map_div₀, map_neg, hfix]
    field_simp
    ring
  · push Not at h
    exfalso
    obtain ⟨x, hx⟩ := hne
    have h1 : (1 : K) + 1 = 0 := by simpa using h 1
    have : σ x = -x := by linear_combination h x
    apply hx
    rw [this]
    linear_combination (-x) * h1

end CFSG.LeanEval.Ore.SUn.Cell
