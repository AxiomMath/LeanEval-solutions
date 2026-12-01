module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT1F

/-!
# Tree commutator witness 1 (`regS 37 * treeQ' gC gD (tree 1)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_4g : stripMat A_4g * stripMat W_4g = stripMat S0 * stripMat Q_4g * (stripMat W_4g * stripMat A_4g) := by
  rw [(mul1 (C := SQ_4g) wf_S0 wf_Q_4g (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_4g 69)), (mul1 (C := AW_4g) wf_A_4g wf_W_4g (by bm_strips4 CFSG.KC.BM.P3A.c_AW_4g 69)), (mul1 (C := WA_4g) wf_W_4g wf_A_4g (by bm_strips4 CFSG.KC.BM.P3A.c_WA_4g 69))]
  exact ((mul1 (C := AW_4g) wf_SQ_4g wf_WA_4g (by bm_strips4 CFSG.KC.BM.P3A.c_G_4g 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_1 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU1, 2, gTV1, 5) := by
  rw [← reg_q_1]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 268) (w := regS 291) ?_
  rw [vR_A_4g, vR_W_4g, v_S0, vR_Q_4g]
  exact comm_4g

end CFSG.LeanEval.Ore.P3AG
