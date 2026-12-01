module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd10

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.xvpW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.xv2W]
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.xvpW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW]
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.xv12W]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1)] ++ [(l0, r0), (l1, r1)] ++ [(l0, r0), (l1, r1)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd10
