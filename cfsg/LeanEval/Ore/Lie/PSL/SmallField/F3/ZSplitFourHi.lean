module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitVec3
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitFourHiMain
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitFourHiRho4
public import LeanEval.Ore.Lie.PSL.SmallField.F3.Corner2

/-!
`split_exists3_four` for `rank (A - 1) ≥ 3`: counting (`SplitFourHiMain`, `SplitFourHiRho4`) plus the corner `rank (A-1) = 3`, `rank (A+1) = 2` (`A ~ J₂(1) ⊕ (-1)I₂`) by an adapted basis and a `decide`d witness table (`Corner1`, `CornerTable`, `Corner2`).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix CFSG.LeanEval.Ore.F2

theorem split_exists3_four_hi {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 3)
    (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (hA : GoodZ A)
    (c0 r0 : Fin (2 + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) (hrk : 3 ≤ (A - 1).rank) :
    ∃ (T Ti : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (r c : Fin (2 + 1) → K)
      (D' : Matrix (Fin (2 + 1)) (Fin (2 + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
  obtain ⟨_, hσ⟩ := rank_ge_two_of_good 2 le_rfl A hA
  have hle : (A - 1).rank ≤ 2 + 2 := by
    have := Matrix.rank_le_width (A - 1); simpa using this
  by_cases h3 : 3 ≤ (A + 1).rank
  · exact four_hi_rN3 hK A hA c0 r0 hc hr hrk h3
  · have h2 : (A + 1).rank = 2 := by omega
    by_cases h4 : (A - 1).rank = 3
    · exact four_hi_corner hK A hA c0 r0 hc hr h4 h2
    · exact four_hi_rho4 hK A hA c0 r0 hc hr (by omega) h2

end CFSG.LeanEval.Ore.F3
