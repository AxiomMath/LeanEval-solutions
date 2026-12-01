module

public import LeanEval.Ore.Lie.GLNielsen.EShape

/-!
# GLNielsen: auxiliary lemma

`cycS_transpose_mul`: the cyclic-shift matrix `cycS K n` is orthogonal (`cycSᵀ * cycS = 1`).
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K]

theorem cycS_transpose_mul (n : ℕ) : (cycS K n).transpose * cycS K n = 1 := by
  ext i j
  simp [cycS, Equiv.Perm.permMatrix, Matrix.mul_apply, PEquiv.toMatrix_apply, Matrix.one_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact i.elim0
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [Finset.sum_eq_single (i - 1)]
  · simp
  · intro b _ hb
    by_cases h : b + 1 = j
    · simp [h, Ne.symm hb]
    · simp [h]
  · simp

end CFSG.LeanEval.Ore.GLNielsen
