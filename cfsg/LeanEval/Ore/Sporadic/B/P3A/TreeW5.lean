module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT5F

/-!
# Tree commutator witness 5 (`regS 37 * treeQ' gC gD (tree 5)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_20b : stripMat A_20b * stripMat W_20b = stripMat S0 * stripMat Q_20b * (stripMat W_20b * stripMat A_20b) := by
  rw [(mul1 (C := SQ_20b) wf_S0 wf_Q_20b (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_20b 69)), (mul1 (C := AW_20b) wf_A_20b wf_W_20b (by bm_strips4 CFSG.KC.BM.P3A.c_AW_20b 69)), (mul1 (C := WA_20b) wf_W_20b wf_A_20b (by bm_strips4 CFSG.KC.BM.P3A.c_WA_20b 69))]
  exact ((mul1 (C := AW_20b) wf_SQ_20b wf_WA_20b (by bm_strips4 CFSG.KC.BM.P3A.c_G_20b 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_5 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU5, 4, gTV5, 3) := by
  rw [← reg_q_5]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 463) (w := regS 490) ?_
  rw [vR_A_20b, vR_W_20b, v_S0, vR_Q_20b]
  exact comm_20b

end CFSG.LeanEval.Ore.P3AG
