module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.YLink

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- Y442 letters of `x` -/
@[expose] def xw : List ℕ := [2, 4, 1, 8, 6, 10, 0, 2]
/-- Y442 letters of `z` -/
@[expose] def zw : List ℕ := [3, 0, 6, 5, 9, 7, 2, 1]
/-- the letters of the commutator `⁅x, z⁆` (the generators are involutions) -/
@[expose] def gw : List ℕ := xw ++ zw ++ xw.reverse ++ zw.reverse

/-- the pair list of `⁅x, z⁆` -/
@[expose] def gp : List (ℕ × ℕ) := CFSG.LeanEval.Ore.M.pairsOf gw
/-- the pair list of `yVWord` (`ζ = (yV)^17`) -/
@[expose] def yvp : List (ℕ × ℕ) := CFSG.LeanEval.Ore.M.pairsOf yVWord

/-- dense word of `⁅x, z⁆^17` -/
@[expose] def l0 : List Native.Gen := pairsWord (List.replicate 17 gp).flatten
/-- dense word of `ζ^1` -/
@[expose] def r0 : List Native.Gen := pairsWord (List.replicate 17 yvp).flatten

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a
