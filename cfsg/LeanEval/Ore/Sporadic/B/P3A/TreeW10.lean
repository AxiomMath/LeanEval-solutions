module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT10F

/-!
# Tree commutator witness 10 (`regS 37 * treeQ' gC gD (tree 10)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_2f : stripMat A_2f * stripMat W_2f = stripMat S0 * stripMat Q_2f * (stripMat W_2f * stripMat A_2f) := by
  rw [(mul1 (C := SQ_2f) wf_S0 wf_Q_2f (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_2f 69)), (mul1 (C := AW_2f) wf_A_2f wf_W_2f (by bm_strips4 CFSG.KC.BM.P3A.c_AW_2f 69)), (mul1 (C := WA_2f) wf_W_2f wf_A_2f (by bm_strips4 CFSG.KC.BM.P3A.c_WA_2f 69))]
  exact ((mul1 (C := AW_2f) wf_SQ_2f wf_WA_2f (by bm_strips4 CFSG.KC.BM.P3A.c_G_2f 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_10 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU10, 6, gTV10, 15) := by
  rw [← reg_q_10]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 702) (w := regS 729) ?_
  rw [vR_A_2f, vR_W_2f, v_S0, vR_Q_2f]
  exact comm_2f

end CFSG.LeanEval.Ore.P3AG
