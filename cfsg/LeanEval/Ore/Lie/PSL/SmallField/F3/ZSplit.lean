module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitLarge
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZSplitFour

/-! The Schur-complement splitting lemma over `F₃`: `n ≥ 5` by `SplitLarge`, `n = 4` by `ZSplitFour`. -/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix CFSG.LeanEval.Ore.F2

theorem split_exists3 {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 3) (k : ℕ) (hk : 2 ≤ k)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hA : GoodZ A)
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (T Ti : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (r c : Fin (k + 1) → K)
      (D' : Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
  by_cases hk3 : 3 ≤ k
  · exact split_exists3_large hK k hk3 A hA c0 r0 hc hr
  · obtain rfl : k = 2 := by omega
    exact split_exists3_four hK A hA c0 r0 hc hr

end CFSG.LeanEval.Ore.F3
