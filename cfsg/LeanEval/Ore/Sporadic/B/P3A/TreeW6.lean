module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT6F

/-!
# Tree commutator witness 6 (`regS 37 * treeQ' gC gD (tree 6)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_8e : stripMat A_8e * stripMat W_8e = stripMat S0 * stripMat Q_8e * (stripMat W_8e * stripMat A_8e) := by
  rw [(mul1 (C := SQ_8e) wf_S0 wf_Q_8e (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_8e 69)), (mul1 (C := AW_8e) wf_A_8e wf_W_8e (by bm_strips4 CFSG.KC.BM.P3A.c_AW_8e 69)), (mul1 (C := WA_8e) wf_W_8e wf_A_8e (by bm_strips4 CFSG.KC.BM.P3A.c_WA_8e 69))]
  exact ((mul1 (C := AW_8e) wf_SQ_8e wf_WA_8e (by bm_strips4 CFSG.KC.BM.P3A.c_G_8e 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_6 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU6, 4, gTV6, 5) := by
  rw [← reg_q_6]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 520) (w := regS 543) ?_
  rw [vR_A_8e, vR_W_8e, v_S0, vR_Q_8e]
  exact comm_8e

end CFSG.LeanEval.Ore.P3AG
