module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT0F

/-!
# Tree commutator witness 0 (`regS 37 * treeQ' gC gD (tree 0)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_4f : stripMat A_4f * stripMat W_4f = stripMat S0 * stripMat Q_4f * (stripMat W_4f * stripMat A_4f) := by
  rw [(mul1 (C := SQ_4f) wf_S0 wf_Q_4f (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_4f 69)), (mul1 (C := AW_4f) wf_A_4f wf_W_4f (by bm_strips4 CFSG.KC.BM.P3A.c_AW_4f 69)), (mul1 (C := WA_4f) wf_W_4f wf_A_4f (by bm_strips4 CFSG.KC.BM.P3A.c_WA_4f 69))]
  exact ((mul1 (C := AW_4f) wf_SQ_4f wf_WA_4f (by bm_strips4 CFSG.KC.BM.P3A.c_G_4f 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_0 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU0, 4, gTV0, 15) := by
  rw [← reg_q_0]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 213) (w := regS 236) ?_
  rw [vR_A_4f, vR_W_4f, v_S0, vR_Q_4f]
  exact comm_4f

end CFSG.LeanEval.Ore.P3AG
