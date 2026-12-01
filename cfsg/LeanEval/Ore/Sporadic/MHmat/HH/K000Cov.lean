module

public import LeanEval.Ore.Sporadic.MHmat.HH.K000Data
public import LeanEval.Ore.Sporadic.MHmat.MTable

/-! M H-Hmat, Co1 class 0 (identity): `covered`. -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M.Hmat.K000

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M CFSG.Monster CFSG.Monster.Generated CFSG.Blueprint CFSG.Monster.Existence

theorem eval_one : xdataM0.eval (XData.wordC x y) = 1 := by
  rw [XData.eval_wordC]; simp [y]

theorem covered : ∀ v ∈ xdataM0.E, xdataM0.eval (XData.wordC x y) * v ∈ commutatorSet Gmat := by
  intro v hv
  rw [eval_one, one_mul]
  exact id_covered_tab xdataM0 gTM qTM iTM iiTM (xdataM_g gH0 MActionTable_gH0) (xdataM_q gH0 MActionTable_gH0)
    (xdataM_img gH0 MActionTable_gH0) (xdataM_imgInv gH0 MActionTable_gH0) x y pre hpre
    (by rw [eval_one]; exact xdataM0.E.one_mem) 0 23 hgij uN hdual aRed hred v hv

end CFSG.LeanEval.Ore.M.Hmat.K000
