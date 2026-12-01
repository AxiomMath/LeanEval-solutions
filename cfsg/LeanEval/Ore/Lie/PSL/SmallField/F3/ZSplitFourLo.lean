module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitVec3
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZLo7

/-!
`split_exists3_four` for `rank (A - 1) ≤ 2` (so = 2 by GoodZ): table-free argument for every n ≥ 4 (worker 93d005ce).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix CFSG.LeanEval.Ore.F2

theorem split_exists3_four_lo {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 3)
    (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (hA : GoodZ A)
    (c0 r0 : Fin (2 + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) (hrk : (A - 1).rank ≤ 2) :
    ∃ (T Ti : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (r c : Fin (2 + 1) → K)
      (D' : Matrix (Fin (2 + 1)) (Fin (2 + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
  obtain ⟨u, l, h1, h2, h3, h4, h5, h6, h7, h8⟩ := split_vec3_four_lo hK A hA c0 r0 hc hr hrk
  exact split_of_vec3 2 A hA.1 c0 r0 u l h1 h2 h3 h4 h5 h6 h7 h8

end CFSG.LeanEval.Ore.F3
