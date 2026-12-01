module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.Cover.Table
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic

/-!
# Class reduction for `SL₃(3)` and `SL₂(3)` under `GL`-conjugation (cyclic vector, kernel-checked)
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open Matrix

def cols2 (r1 r2 : Fin 2 → F3) : Matrix (Fin 2) (Fin 2) F3 :=
  Matrix.of fun i j => (![r1 i, r2 i] : Fin 2 → F3) j

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
theorem key2 : ∀ A : Matrix (Fin 2) (Fin 2) F3, A.det = 1 →
    (∃ v : Fin 2 → F3, (cols2 v (A.mulVec v)).det ≠ 0 ∧
      A * cols2 v (A.mulVec v) = cols2 v (A.mulVec v) * rep2 A.trace.val) ∨
    A = 1 ∨ A = !![2, 0; 0, 2] := by
  decide +kernel

theorem red2 (A : Matrix (Fin 2) (Fin 2) F3) (h : A.det = 1) :
    ∃ j : ℕ, j < 5 ∧ ∃ R : Matrix (Fin 2) (Fin 2) F3, R.det ≠ 0 ∧ A * R = R * rep2 j := by
  rcases key2 A h with ⟨v, h1, h2⟩ | rfl | rfl
  · refine ⟨_, ?_, _, h1, h2⟩
    have := ZMod.val_lt A.trace
    omega
  · exact ⟨3, by norm_num, 1, by simp, by simp [rep2]⟩
  · exact ⟨4, by norm_num, 1, by simp, by simp [rep2]⟩

end CFSG.LeanEval.Ore.ExcResidue.F4Three
