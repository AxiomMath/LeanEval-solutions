module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT13F

/-!
# Tree commutator witness 13 (`regS 37 * treeQ' gC gD (tree 13)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_10c : stripMat A_10c * stripMat W_10c = stripMat S0 * stripMat Q_10c * (stripMat W_10c * stripMat A_10c) := by
  rw [(mul1 (C := SQ_10c) wf_S0 wf_Q_10c (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_10c 69)), (mul1 (C := AW_10c) wf_A_10c wf_W_10c (by bm_strips4 CFSG.KC.BM.P3A.c_AW_10c 69)), (mul1 (C := WA_10c) wf_W_10c wf_A_10c (by bm_strips4 CFSG.KC.BM.P3A.c_WA_10c 69))]
  exact ((mul1 (C := AW_10c) wf_SQ_10c wf_WA_10c (by bm_strips4 CFSG.KC.BM.P3A.c_G_10c 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_13 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU13, 4, gTV13, 3) := by
  rw [← reg_q_13]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 860) (w := regS 881) ?_
  rw [vR_A_10c, vR_W_10c, v_S0, vR_Q_10c]
  exact comm_10c

end CFSG.LeanEval.Ore.P3AG
