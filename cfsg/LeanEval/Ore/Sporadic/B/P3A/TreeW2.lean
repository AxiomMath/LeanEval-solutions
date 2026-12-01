module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT2F

/-!
# Tree commutator witness 2 (`regS 37 * treeQ' gC gD (tree 2)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_4h : stripMat A_4h * stripMat W_4h = stripMat S0 * stripMat Q_4h * (stripMat W_4h * stripMat A_4h) := by
  rw [(mul1 (C := SQ_4h) wf_S0 wf_Q_4h (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_4h 69)), (mul1 (C := AW_4h) wf_A_4h wf_W_4h (by bm_strips4 CFSG.KC.BM.P3A.c_AW_4h 69)), (mul1 (C := WA_4h) wf_W_4h wf_A_4h (by bm_strips4 CFSG.KC.BM.P3A.c_WA_4h 69))]
  exact ((mul1 (C := AW_4h) wf_SQ_4h wf_WA_4h (by bm_strips4 CFSG.KC.BM.P3A.c_G_4h 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_2 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU2, 2, gTV2, 15) := by
  rw [← reg_q_2]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 310) (w := regS 331) ?_
  rw [vR_A_4h, vR_W_4h, v_S0, vR_Q_4h]
  exact comm_4h

end CFSG.LeanEval.Ore.P3AG
