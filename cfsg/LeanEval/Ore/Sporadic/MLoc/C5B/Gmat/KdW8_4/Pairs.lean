module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.WW78
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_4

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al8_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.al8_4W]
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.be8_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be8_4W]
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al8_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.be8_4W]
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp4W, CFSG.LeanEval.Ore.M.C5B.Gmat.rep8W, CFSG.LeanEval.Ore.M.C5B.Gmat.be8_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.al8_4W]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2)] ++ [(l0, r0), (l1, r1), (l2, r2)] ++ [(l0, r0), (l1, r1), (l2, r2)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_4
