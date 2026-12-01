module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT16F

/-!
# Tree commutator witness 16 (`regS 37 * treeQ' gC gD (tree 16)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_14b : stripMat A_14b * stripMat W_14b = stripMat S0 * stripMat Q_14b * (stripMat W_14b * stripMat A_14b) := by
  rw [(mul1 (C := SQ_14b) wf_S0 wf_Q_14b (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_14b 69)), (mul1 (C := AW_14b) wf_A_14b wf_W_14b (by bm_strips4 CFSG.KC.BM.P3A.c_AW_14b 69)), (mul1 (C := WA_14b) wf_W_14b wf_A_14b (by bm_strips4 CFSG.KC.BM.P3A.c_WA_14b 69))]
  exact ((mul1 (C := AW_14b) wf_SQ_14b wf_WA_14b (by bm_strips4 CFSG.KC.BM.P3A.c_G_14b 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_16 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU16, 3, gTV16, 7) := by
  rw [← reg_q_16]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 1016) (w := regS 1041) ?_
  rw [vR_A_14b, vR_W_14b, v_S0, vR_Q_14b]
  exact comm_14b

end CFSG.LeanEval.Ore.P3AG
