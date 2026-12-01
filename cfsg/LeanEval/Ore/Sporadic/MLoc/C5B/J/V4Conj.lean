module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.IdV
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.HD5

/-!
# C5B-J: the three involutions `v'`, `v2`, `v1v2` of the Klein four-group are 2B (conjugate to `xGmat`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

set_option maxRecDepth 100000

theorem isConj_vp_xGmat : IsConj (gw Id.c5_vp) xGmat := Id.isConj_vp_xGmat

theorem isConj_v2_xGmat : IsConj (gw Id.c5_v2) xGmat := by
  have h : IsConj (gw Id.c5_vp) (gw Id.c5_v2) := by
    refine isConj_iff.2 ⟨((wordElt aG bG cw_v2 : HG) : Gmat), ?_⟩
    have := congrArg (fun y : HG => (y : Gmat)) xv2G_conj
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
    exact this.symm
  exact h.symm.trans Id.isConj_vp_xGmat

theorem isConj_v12_xGmat : IsConj (gw Id.c5_v12) xGmat := by
  have h : IsConj (gw Id.c5_vp) (gw Id.c5_v12) := by
    refine isConj_iff.2 ⟨((wordElt aG bG cw_v12 : HG) : Gmat), ?_⟩
    have := congrArg (fun y : HG => (y : Gmat)) xv12G_conj
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
    exact this.symm
  exact h.symm.trans Id.isConj_vp_xGmat

end CFSG.LeanEval.Ore.M.C5B.Gmat
