module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Nodup

/-!
# Kernel-friendly duplicate test

`maskGo m l` walks a list of naturals, keeping a bitmask of the values seen so far.
-/

public section

namespace CFSG.LeanEval.Ore.Class

/-- Duplicate test on a list of naturals, accumulating the seen values in the bitmask `m`. -/
@[expose] def maskGo (m : ℕ) : List ℕ → Bool
  | [] => true
  | v :: l => !m.testBit v && maskGo (m ||| 2 ^ v) l

/-- If `maskGo m l` succeeds then `l` has no duplicates and avoids the bits already set in `m`. -/
theorem maskGo_spec (l : List ℕ) : ∀ m, maskGo m l = true → l.Nodup ∧ ∀ v ∈ l, m.testBit v = false := by
  induction l with
  | nil => intro m _; simp
  | cons v l ih =>
    intro m h
    simp only [maskGo, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih _ h2
    refine ⟨List.nodup_cons.2 ⟨fun hv => ?_, ih1⟩, fun w hw => ?_⟩
    · have := ih2 v hv
      rw [Nat.testBit_or, Nat.testBit_two_pow] at this
      simp at this
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact h1
      · have := ih2 w hw
        rw [Nat.testBit_or] at this
        exact (by simpa using this : _ ∧ _).1

/-- `maskGo 0 l = true` certifies `l.Nodup`. -/
theorem nodup_of_maskGo {l : List ℕ} (h : maskGo 0 l = true) : l.Nodup := (maskGo_spec l 0 h).1

end CFSG.LeanEval.Ore.Class
