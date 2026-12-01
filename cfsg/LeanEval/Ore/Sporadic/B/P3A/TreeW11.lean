module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT11F

/-!
# Tree commutator witness 11 (`regS 37 * treeQ' gC gD (tree 11)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_4j : stripMat A_4j * stripMat W_4j = stripMat S0 * stripMat Q_4j * (stripMat W_4j * stripMat A_4j) := by
  rw [(mul1 (C := SQ_4j) wf_S0 wf_Q_4j (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_4j 69)), (mul1 (C := AW_4j) wf_A_4j wf_W_4j (by bm_strips4 CFSG.KC.BM.P3A.c_AW_4j 69)), (mul1 (C := WA_4j) wf_W_4j wf_A_4j (by bm_strips4 CFSG.KC.BM.P3A.c_WA_4j 69))]
  exact ((mul1 (C := AW_4j) wf_SQ_4j wf_WA_4j (by bm_strips4 CFSG.KC.BM.P3A.c_G_4j 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_11 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU11, 6, gTV11, 7) := by
  rw [← reg_q_11]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 753) (w := regS 782) ?_
  rw [vR_A_4j, vR_W_4j, v_S0, vR_Q_4j]
  exact comm_4j

end CFSG.LeanEval.Ore.P3AG
