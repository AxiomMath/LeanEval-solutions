module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupTurnDefect
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

@[expose] public section

/-! Exact cancellation lengths for Nielsen shortening arguments. -/
namespace Submission.FreeGroupCancellationLength

open FreeGroup

variable {α : Type*} [DecidableEq α]

def length (x : FreeGroup α) : ℕ := x.toWord.length

def cancellation (x y : FreeGroup α) : ℕ :=
  (length x + length y - length (x * y)) / 2

@[simp] theorem length_one : length (1 : FreeGroup α) = 0 := rfl

@[simp] theorem length_inv (x : FreeGroup α) : length x⁻¹ = length x := by
  simp [length, toWord_inv, invRev]

theorem length_eq_zero_iff (x : FreeGroup α) : length x = 0 ↔ x = 1 := by
  simp [length, List.length_eq_zero_iff]

theorem cancellation_decomposition (x y : FreeGroup α) :
    ∃ p s q : List (α × Bool),
      x.toWord = p ++ s ∧ y.toWord = invRev s ++ q ∧
      (x * y).toWord = p ++ q ∧ IsReduced (p ++ q) ∧
      cancellation x y = s.length := by
  obtain ⟨p, s, q, hx, hy, hr⟩ :=
    Submission.FreeGroupTurnScore.exists_cancellation_decomposition x.toWord y.toWord
      x.isReduced_toWord y.isReduced_toWord
  have hp : (x * y).toWord = p ++ q := by
    rw [toWord_mul, ← hr.reduce_eq]
    apply reduce.sound
    rw [hx, hy]
    simp only [← mul_mk, ← inv_mk]
    group
  refine ⟨p, s, q, hx, hy, hp, hr, ?_⟩
  simp only [cancellation, length, hx, hy, hp, List.length_append,
    invRev, List.length_reverse, List.length_map]
  omega

theorem twice_cancellation (x y : FreeGroup α) :
    2 * cancellation x y + length (x * y) = length x + length y := by
  obtain ⟨p, s, q, hx, hy, hp, _, hc⟩ := cancellation_decomposition x y
  simp only [hc, length, hx, hy, hp, List.length_append, invRev,
    List.length_reverse, List.length_map]
  omega

theorem cancellation_le_left (x y : FreeGroup α) : cancellation x y ≤ length x := by
  obtain ⟨p, s, q, hx, hy, hp, hr, hc⟩ := cancellation_decomposition x y
  simp [hc, length, hx]

theorem cancellation_le_right (x y : FreeGroup α) : cancellation x y ≤ length y := by
  obtain ⟨p, s, q, hx, hy, hp, hr, hc⟩ := cancellation_decomposition x y
  simp [hc, length, hy, invRev]

theorem cancellation_inv (x y : FreeGroup α) :
    cancellation y⁻¹ x⁻¹ = cancellation x y := by
  simp only [cancellation, length_inv, ← mul_inv_rev]
  rw [Nat.add_comm]

theorem cyclic_reduction_nonempty (x : FreeGroup α) (hx : x ≠ 1) :
    reduceCyclically x.toWord ≠ [] := by
  intro hc
  have h := congrArg mk (reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
  rw [hc] at h
  simp only [List.append_nil, ← mul_mk, ← inv_mk, mul_inv_cancel, mk_toWord] at h
  exact hx h.symm

theorem length_square (x : FreeGroup α) :
    length (x ^ 2) = length x + (reduceCyclically x.toWord).length := by
  have he := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
  simp only [List.length_append, invRev, List.length_reverse, List.length_map] at he
  unfold length
  rw [toWord_pow, show 2 = 1 + 1 from rfl,
    reduceCyclically.reduce_flatten_replicate_succ x.isReduced_toWord]
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.length_append,
    invRev, List.length_reverse, List.length_map]
  omega

theorem twice_self_cancellation_lt (x : FreeGroup α) (hx : x ≠ 1) :
    2 * cancellation x x < length x := by
  have hp : 0 < (reduceCyclically x.toWord).length :=
    List.length_pos_iff.mpr (cyclic_reduction_nonempty x hx)
  have hc := twice_cancellation x x
  have hs := length_square x
  rw [pow_two] at hs
  omega

end Submission.FreeGroupCancellationLength
