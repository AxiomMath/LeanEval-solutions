module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Main

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

set_option maxRecDepth 100000

theorem P6_0 : wordLin (catR [bW, aiW, biW, biW, aW, xv2W]) = wordLin (catR [xv2W, bW, aiW, biW, biW, aW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.kd6_eq.1

theorem P6_1 : wordLin (catR [aW, aW, biW, aiW, bW, aiW, xv2W]) = wordLin (catR [xv2W, aW, aW, biW, aiW, bW, aiW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.kd6_eq.2.1

theorem P6_2 : wordLin (catR [biW, aW, biW, aW, biW, aW, biW, aW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW]) = wordLin (catR [xv12W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.kd6_eq.2.2.1

theorem P6_3 : wordLin (catR [bW, aW, bW, bW, xv12W]) = wordLin (catR [xv12W, bW, aW, bW, bW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.kd6_eq.2.2.2

theorem hcx_v2_1 : prodG [bW, aiW, biW, biW, aW, xv2W] = prodG [xv2W, bW, aiW, biW, biW, aW] :=
  eqL P6_0

theorem hcx_v2_2 : prodG [aW, aW, biW, aiW, bW, aiW, xv2W] = prodG [xv2W, aW, aW, biW, aiW, bW, aiW] :=
  eqL P6_1

theorem hxv_v12 : prodG [biW, aW, biW, aW, biW, aW, biW, aW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW] = prodG [xv12W] :=
  eqL P6_2

theorem hcx_v12_1 : prodG [bW, aW, bW, bW, xv12W] = prodG [xv12W, bW, aW, bW, bW] :=
  eqL P6_3

end CFSG.LeanEval.Ore.M.C5B.Gmat
