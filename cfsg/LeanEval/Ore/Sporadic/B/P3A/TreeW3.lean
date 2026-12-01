module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT3F

/-!
# Tree commutator witness 3 (`regS 37 * treeQ' gC gD (tree 3)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_4i : stripMat A_4i * stripMat W_4i = stripMat S0 * stripMat Q_4i * (stripMat W_4i * stripMat A_4i) := by
  rw [(mul1 (C := SQ_4i) wf_S0 wf_Q_4i (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_4i 69)), (mul1 (C := AW_4i) wf_A_4i wf_W_4i (by bm_strips4 CFSG.KC.BM.P3A.c_AW_4i 69)), (mul1 (C := WA_4i) wf_W_4i wf_A_4i (by bm_strips4 CFSG.KC.BM.P3A.c_WA_4i 69))]
  exact ((mul1 (C := AW_4i) wf_SQ_4i wf_WA_4i (by bm_strips4 CFSG.KC.BM.P3A.c_G_4i 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_3 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU3, 1, gTV3, 5) := by
  rw [← reg_q_3]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 361) (w := regS 382) ?_
  rw [vR_A_4i, vR_W_4i, v_S0, vR_Q_4i]
  exact comm_4i

end CFSG.LeanEval.Ore.P3AG
