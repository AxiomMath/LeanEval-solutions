module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT17F

/-!
# Tree commutator witness 17 (`regS 37 * treeQ' gC gD (tree 17)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_14c : stripMat A_14c * stripMat W_14c = stripMat S0 * stripMat Q_14c * (stripMat W_14c * stripMat A_14c) := by
  rw [(mul1 (C := SQ_14c) wf_S0 wf_Q_14c (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_14c 69)), (mul1 (C := AW_14c) wf_A_14c wf_W_14c (by bm_strips4 CFSG.KC.BM.P3A.c_AW_14c 69)), (mul1 (C := WA_14c) wf_W_14c wf_A_14c (by bm_strips4 CFSG.KC.BM.P3A.c_WA_14c 69))]
  exact ((mul1 (C := AW_14c) wf_SQ_14c wf_WA_14c (by bm_strips4 CFSG.KC.BM.P3A.c_G_14c 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_17 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU17, 6, gTV17, 15) := by
  rw [← reg_q_17]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 1062) (w := regS 1087) ?_
  rw [vR_A_14c, vR_W_14c, v_S0, vR_Q_14c]
  exact comm_14c

end CFSG.LeanEval.Ore.P3AG
