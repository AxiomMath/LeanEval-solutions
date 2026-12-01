module

public import LeanEval.Ore.Lie.GLCore.Split2Exist
public import LeanEval.Ore.Lie.GLCore.Split2Rank
public import LeanEval.Ore.Lie.GLCore.Split2ExcX1
public import LeanEval.Ore.Lie.GLCore.Split2ExcX2

/-!
# split_two: the exceptional classes (`S = 1`)

For `N = 6` over `𝔽₂`: `A² + A + 1 = 0` (`Split2ExcX1`) and `(A-1)² = 0`, `rank (A-1) = 3`
(`Split2ExcX2`).  In both we exhibit biorthogonal data with Schur complement `S = 1`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem split2_biorth_exc [Finite K] (hK : Nat.card K = 2) (n : ℕ) (hn : 3 ≤ n)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1) (hA : 2 ≤ (A - 1).rank)
    (hexc : Exc2 A) (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (Xm : Matrix (Fin (3 + n)) (Fin 3) K) (Lm : Matrix (Fin 3) (Fin (3 + n)) K)
      (Y : Matrix (Fin (3 + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (3 + n)) K),
      Lm * Xm = 1 ∧ Lm * (A - 1) * Xm = 0 ∧ Lm * Y = 0 ∧ Z * Y = 1 ∧ Z * Xm = 0 ∧
      Y * Z + Xm * Lm = 1 ∧ (A - 1) * Xm ≠ 0 ∧ Lm * (A - 1) * Y ≠ 0 ∧ Lm *ᵥ c0 ≠ 0 ∧
      r0 ᵥ* Xm ≠ 0 ∧
      (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) = 1 ∨
        2 ≤ (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) - 1).rank) := by
  obtain ⟨hN, hcase⟩ := hexc
  have hn3 : n = 3 := by omega
  subst hn3
  rcases hcase with h | ⟨h, hrk⟩
  · exact split2_exc_X1 hK A h c0 r0 hc hr
  · exact split2_exc_X2 A h hrk c0 r0 hc hr

end CFSG.LeanEval.Ore.GLCore
