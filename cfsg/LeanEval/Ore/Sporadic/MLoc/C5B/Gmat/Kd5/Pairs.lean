module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.wcW]
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.wcW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW]
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.wcW]
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.wcW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.wcW]
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW]
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.xvpW]
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.xvpW]
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.xvpW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW]
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.xvpW]
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.xvpW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW]
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.xv2W]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd5
