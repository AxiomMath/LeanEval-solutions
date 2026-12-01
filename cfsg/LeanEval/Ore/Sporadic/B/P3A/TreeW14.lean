module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT14F

/-!
# Tree commutator witness 14 (`regS 37 * treeQ' gC gD (tree 14)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_10d : stripMat A_10d * stripMat W_10d = stripMat S0 * stripMat Q_10d * (stripMat W_10d * stripMat A_10d) := by
  rw [(mul1 (C := SQ_10d) wf_S0 wf_Q_10d (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_10d 69)), (mul1 (C := AW_10d) wf_A_10d wf_W_10d (by bm_strips4 CFSG.KC.BM.P3A.c_AW_10d 69)), (mul1 (C := WA_10d) wf_W_10d wf_A_10d (by bm_strips4 CFSG.KC.BM.P3A.c_WA_10d 69))]
  exact ((mul1 (C := AW_10d) wf_SQ_10d wf_WA_10d (by bm_strips4 CFSG.KC.BM.P3A.c_G_10d 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_14 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU14, 4, gTV14, 15) := by
  rw [← reg_q_14]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 905) (w := regS 934) ?_
  rw [vR_A_10d, vR_W_10d, v_S0, vR_Q_10d]
  exact comm_10d

end CFSG.LeanEval.Ore.P3AG
