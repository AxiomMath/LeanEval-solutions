module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT12F

/-!
# Tree commutator witness 12 (`regS 37 * treeQ' gC gD (tree 12)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_8h : stripMat A_8h * stripMat W_8h = stripMat S0 * stripMat Q_8h * (stripMat W_8h * stripMat A_8h) := by
  rw [(mul1 (C := SQ_8h) wf_S0 wf_Q_8h (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_8h 69)), (mul1 (C := AW_8h) wf_A_8h wf_W_8h (by bm_strips4 CFSG.KC.BM.P3A.c_AW_8h 69)), (mul1 (C := WA_8h) wf_W_8h wf_A_8h (by bm_strips4 CFSG.KC.BM.P3A.c_WA_8h 69))]
  exact ((mul1 (C := AW_8h) wf_SQ_8h wf_WA_8h (by bm_strips4 CFSG.KC.BM.P3A.c_G_8h 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_12 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU12, 3, gTV12, 7) := by
  rw [← reg_q_12]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 807) (w := regS 830) ?_
  rw [vR_A_8h, vR_W_8h, v_S0, vR_Q_8h]
  exact comm_8h

end CFSG.LeanEval.Ore.P3AG
