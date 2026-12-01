module

public import LeanEval.Ore.Sporadic.BD.P5B.No25Chk

/-!
# Kernel-checked finite facts for `gamma_no_V4_avoiding_neg` (see `No25Chk`)
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B.No25

open T2

theorem v4_all : ∀ i ∈ invIdx, ∀ j ∈ invIdx, V4Chk i j := by decide +kernel
theorem z4_all : ∀ j ∈ ord4Idx, Z4Chk j := by decide +kernel
theorem inv_complete : ∀ i < 256, mmul (Lat i) (Lat i) = idM → i = 0 ∨ i ∈ invIdx := by decide +kernel
theorem ord4_complete : ∀ j < 256, mmul (Lat j) (Lat j) ≠ idM →
    mmul (mmul (Lat j) (Lat j)) (mmul (Lat j) (Lat j)) = idM → j ∈ ord4Idx := by decide +kernel
theorem lat_zero : Lat 0 = idM := by decide +kernel

/-- the Sylow-`5` rows other than the identity have rank of `Ω - 1` at least `4` -/
theorem rank5_ge_four : ∀ i : ℕ, 1 ≤ i → i < 25 → 4 ≤ (toMat (T5.Lat5 i) - 1).rank := by
  intro i h1 h2
  refine four_le_rank_of_indep _ (fun k => Fin.ofNat 6 ((colIdx.getD i []).getD k 0)) ?_
  revert i
  decide +kernel

end CFSG.LeanEval.Ore.M.C5B.No25
