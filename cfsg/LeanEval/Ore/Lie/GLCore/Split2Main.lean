module

public import LeanEval.Ore.Lie.GLCore.Split2Asm
public import LeanEval.Ore.Lie.GLCore.Split2Exc

/-!
# split_two: biorthogonal data (vector-level statement of `split_two`)

`split2_biorth` provides exactly the hypotheses of `splitData_of_biorth` for `d = 3`, `G = Good2`
(`Good2 S` unfolded, so this file does not import `Split.lean`).
`Split.lean` then proves `split_two` by `splitData_of_biorth` + `split2_biorth`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem split2_biorth [Finite K] (hK : Nat.card K = 2) (n : ℕ) (hn : 3 ≤ n)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1) (hA : 2 ≤ (A - 1).rank)
    (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (Xm : Matrix (Fin (3 + n)) (Fin 3) K) (Lm : Matrix (Fin 3) (Fin (3 + n)) K)
      (Y : Matrix (Fin (3 + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (3 + n)) K),
      Lm * Xm = 1 ∧ Lm * (A - 1) * Xm = 0 ∧ Lm * Y = 0 ∧ Z * Y = 1 ∧ Z * Xm = 0 ∧
      Y * Z + Xm * Lm = 1 ∧ (A - 1) * Xm ≠ 0 ∧ Lm * (A - 1) * Y ≠ 0 ∧ Lm *ᵥ c0 ≠ 0 ∧
      r0 ᵥ* Xm ≠ 0 ∧
      (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) = 1 ∨
        2 ≤ (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) - 1).rank) := by
  by_cases hexc : Exc2 A
  · exact split2_biorth_exc hK n hn A hdet hA hexc c0 r0 hc hr
  · obtain ⟨x, u, hF⟩ := frame2_exists hK n hn A hdet hA hexc c0 r0 hc hr
    have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
    exact split2_biorth_of_frame hK n A A⁻¹ (Matrix.mul_nonsing_inv A hu) c0 r0 x u hF

end CFSG.LeanEval.Ore.GLCore
