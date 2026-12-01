module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Tactic.NormNum

/-!
# `35, 75, 63` and `-1` generate the units mod 104
-/

public section

namespace CFSG.LeanEval.Ore.M.NonReal

theorem gen104_key : ∀ u, u < 104 → u.Coprime 104 →
    ∃ a < 6, ∃ b < 6, ∃ c < 12, (u ≡ 35 ^ a * 75 ^ b * 63 ^ c [MOD 104] ∨
      u + 35 ^ a * 75 ^ b * 63 ^ c ≡ 0 [MOD 104]) := by
  decide +kernel

theorem gen104 : ∀ u, u < 104 → u.Coprime 104 → ∃ l : List ℕ, (∀ x ∈ l, x ∈ [35, 75, 63]) ∧
    (u ≡ l.prod [MOD 104] ∨ u + l.prod ≡ 0 [MOD 104]) := by
  intro u hu hc
  obtain ⟨a, -, b, -, c, -, h⟩ := gen104_key u hu hc
  refine ⟨List.replicate a 35 ++ List.replicate b 75 ++ List.replicate c 63, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simp [List.eq_of_mem_replicate hx]
    · simp [List.eq_of_mem_replicate hx]
    · simp [List.eq_of_mem_replicate hx]
  · simpa [List.prod_append, List.prod_replicate, mul_assoc] using h

end CFSG.LeanEval.Ore.M.NonReal
