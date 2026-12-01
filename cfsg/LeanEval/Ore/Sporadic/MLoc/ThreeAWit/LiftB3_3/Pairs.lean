module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.YLink

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_3

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

/-- the Y442 word `y` (letters `< 11`) lifting the class `3` of `Fi24'` (found by `tools/m3a_lift`) -/
@[expose] def yw : List ℕ := [2, 3, 5, 9, 5, 9]

/-- the pair list of `y` -/
@[expose] def yp : List (ℕ × ℕ) := CFSG.LeanEval.Ore.M.pairsOf yw

/-- the dense word of `(pairsOf y)^3`: it must be the identity of the Monster -/
@[expose] def l0 : List Native.Gen := pairsWord (List.replicate 3 yp).flatten
@[expose] def r0 : List Native.Gen := []

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_3
