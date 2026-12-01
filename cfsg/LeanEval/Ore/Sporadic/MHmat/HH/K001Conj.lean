module

public import LeanEval.Ore.Sporadic.MHmat.HH.K001Cov
public import LeanEval.Ore.Sporadic.MHmat.MCo1Final

/-! M H-Hmat, Co1 class 1: the conjugacy check and the packaged `ClassDataR`. -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M.Hmat.K001

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M

@[expose] def tw : List ℕ := [2, 0, 3, 0, 2, 0, 2, 0, 2, 0, 3, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 3, 0, 2, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0]

theorem conj_check : wordL24 (tw ++ flatM (XData.wordC x y) ++ invW24 tw) = repRows 1 := by
  decide +kernel

/-- the data of class 1 -/
@[expose] noncomputable def data : ClassDataR co1Inputs 1 (repRows 1) :=
  { x := x, y := y, covered := covered, tw := tw, conj_check := conj_check, hrep := co1Rep_matrix 1 }

end CFSG.LeanEval.Ore.M.Hmat.K001
