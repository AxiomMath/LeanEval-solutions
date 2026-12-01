module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Id0
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.WordsV
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.KdV.Main

/-!
# C5B: `v'` is conjugate to `xGmat` (it is a 2B involution)

The conjugator `c5_cjv` is found with mmgroup's `conjugate_involution` (`numerics/c5b/gen_vpconj.py`);
the identity `wordLin (c5_vp ++ c5_cjv) = wordLin (c5_cjv ++ xW)` is kernel-checked in `KdV`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Id

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem PV : wordLin (c5_vp ++ c5_cjv) = wordLin (c5_cjv ++ xW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.KdV.kdv_eq

theorem hcj_vp : gw c5_cjv * gw c5_vp * (gw c5_cjv)⁻¹ = gw xW := by
  refine conj_of_comm ?_
  exact eq22 (a:=c5_cjv) (b:=c5_vp) (c:=xW) (d:=c5_cjv) PV

/-- **`v'` is 2B**: conjugate to `xGmat` -/
theorem isConj_vp_xGmat : IsConj (gw c5_vp) xGmat :=
  isConj_iff.2 ⟨gw c5_cjv, by rw [← gw_xW]; exact hcj_vp⟩

end CFSG.LeanEval.Ore.M.C5B.Id
