module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT7F

/-!
# Tree commutator witness 7 (`regS 37 * treeQ' gC gD (tree 7)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_8f : stripMat A_8f * stripMat W_8f = stripMat S0 * stripMat Q_8f * (stripMat W_8f * stripMat A_8f) := by
  rw [(mul1 (C := SQ_8f) wf_S0 wf_Q_8f (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_8f 69)), (mul1 (C := AW_8f) wf_A_8f wf_W_8f (by bm_strips4 CFSG.KC.BM.P3A.c_AW_8f 69)), (mul1 (C := WA_8f) wf_W_8f wf_A_8f (by bm_strips4 CFSG.KC.BM.P3A.c_WA_8f 69))]
  exact ((mul1 (C := AW_8f) wf_SQ_8f wf_WA_8f (by bm_strips4 CFSG.KC.BM.P3A.c_G_8f 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_7 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU7, 12, gTV7, 15) := by
  rw [← reg_q_7]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 567) (w := regS 584) ?_
  rw [vR_A_8f, vR_W_8f, v_S0, vR_Q_8f]
  exact comm_8f

end CFSG.LeanEval.Ore.P3AG
