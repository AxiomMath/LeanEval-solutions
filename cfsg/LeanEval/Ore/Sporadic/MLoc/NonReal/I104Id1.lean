module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.I104Id0

/-!
# NonReal: final hypotheses for order 104

The last hypotheses of `mem_of_data_104`: `hg1o` (`g^104 = 1`), `hCg` (`Cgc` inverts-by-cubing `g^52 = t`), `hg18` (`g^8 ≠ 1`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I104

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem hg1o : gw w104_G ^ 104 = 1 := by
  rw [G_104]; exact gw_nil

theorem hCg : gw w104_Cgc * gw w104_G ^ 52 * (gw w104_Cgc)⁻¹ = tGmat := by
  have h : gw w104_Cgc * gw w104_G_p52 = gw tStarW * gw w104_Cgc := eq22 (a:=w104_Cgc) (b:=w104_G_p52) (c:=tStarW) (d:=w104_Cgc) P66
  rw [gw_tStarW, ← G_52] at h
  exact conj_of_comm h

theorem hg18 : gw w104_G ^ 8 ≠ 1 := by
  rw [G_8]
  exact gw_ne_one_of_wl P67

end CFSG.LeanEval.Ore.M.NonReal.I104
