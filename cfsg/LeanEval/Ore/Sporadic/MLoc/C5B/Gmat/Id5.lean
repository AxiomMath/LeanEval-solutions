module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5.Main

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

set_option maxRecDepth 100000

theorem P5_0 : wordLin (catR [aiW, aiW, bW, aiW, aiW, bW, aiW, aiW, bW]) = wordLin (catR [wcW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5.kd5_eq.1

theorem P5_1 : wordLin (catR [wcW, aW]) = wordLin (catR [aW, wcW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5.kd5_eq.2.1

theorem P5_2 : wordLin (catR [wcW, bW]) = wordLin (catR [bW, wcW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5.kd5_eq.2.2.1

theorem P5_3 : wordLin (catR [biW, aW, biW, aW, biW, aW, biW, aW]) = wordLin (catR [xvpW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5.kd5_eq.2.2.2.1

theorem P5_4 : wordLin (catR [biW, aW, xvpW]) = wordLin (catR [xvpW, biW, aW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5.kd5_eq.2.2.2.2.1

theorem P5_5 : wordLin (catR [aW, bW, bW, aiW, biW, aW, bW, xvpW]) = wordLin (catR [xvpW, aW, bW, bW, aiW, biW, aW, bW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5.kd5_eq.2.2.2.2.2.1

theorem P5_6 : wordLin (catR [aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW]) = wordLin (catR [xv2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5.kd5_eq.2.2.2.2.2.2

theorem hcw : prodG [aiW, aiW, bW, aiW, aiW, bW, aiW, aiW, bW] = prodG [wcW] :=
  eqL P5_0

theorem hwa : prodG [wcW, aW] = prodG [aW, wcW] :=
  eqL P5_1

theorem hwb : prodG [wcW, bW] = prodG [bW, wcW] :=
  eqL P5_2

theorem hxv_vp : prodG [biW, aW, biW, aW, biW, aW, biW, aW] = prodG [xvpW] :=
  eqL P5_3

theorem hcx_vp_1 : prodG [biW, aW, xvpW] = prodG [xvpW, biW, aW] :=
  eqL P5_4

theorem hcx_vp_2 : prodG [aW, bW, bW, aiW, biW, aW, bW, xvpW] = prodG [xvpW, aW, bW, bW, aiW, biW, aW, bW] :=
  eqL P5_5

theorem hxv_v2 : prodG [aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW, aiW, bW, bW, aW, biW] = prodG [xv2W] :=
  eqL P5_6

end CFSG.LeanEval.Ore.M.C5B.Gmat
