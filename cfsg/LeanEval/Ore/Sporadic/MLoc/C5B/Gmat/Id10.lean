module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd10.Main

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

set_option maxRecDepth 100000

theorem P10_0 : wordLin (catR [biW, biW, aiW, biW, aiW, biW, aiW, xvpW, aW, bW, aW, bW, aW, bW, bW]) = wordLin (catR [xv2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd10.kd10_eq.1

theorem P10_1 : wordLin (catR [aW, biW, biW, biW, aiW, bW, aW, xvpW, aiW, biW, aW, bW, bW, bW, aiW]) = wordLin (catR [xv12W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd10.kd10_eq.2

theorem hconj_v2 : prodG [biW, biW, aiW, biW, aiW, biW, aiW, xvpW, aW, bW, aW, bW, aW, bW, bW] = prodG [xv2W] :=
  eqL P10_0

theorem hconj_v12 : prodG [aW, biW, biW, biW, aiW, bW, aW, xvpW, aiW, biW, aW, bW, bW, bW, aiW] = prodG [xv12W] :=
  eqL P10_1

end CFSG.LeanEval.Ore.M.C5B.Gmat
