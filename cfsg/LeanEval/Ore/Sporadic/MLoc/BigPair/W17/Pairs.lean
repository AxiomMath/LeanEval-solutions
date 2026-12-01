module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.YLink

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W17

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

/-- Y442 letters of `y` (28) -/
@[expose] def yw : List ℕ := [0, 7, 8, 5, 9, 3, 8, 2, 1, 5, 6, 1, 10, 9, 1, 10, 5, 2, 1, 10, 1, 3, 0, 8, 3, 5, 9, 1]
/-- Y442 letters of `g` (132) -/
@[expose] def gw : List ℕ := [10, 0, 9, 0, 10, 6, 5, 9, 0, 9, 5, 6, 2, 0, 5, 9, 0, 1, 0, 9, 5, 0, 2, 5, 1, 10, 0, 9, 0, 10, 1, 5, 5, 10, 0, 9, 0, 10, 0, 6, 5, 1, 3, 0, 2, 1, 9, 0, 6, 7, 5, 6, 2, 7, 3, 10, 2, 0, 1, 2, 0, 5, 9, 0, 6, 5, 1, 0, 2, 3, 6, 7, 6, 1, 5, 2, 1, 2, 6, 5, 10, 0, 9, 1, 2, 0, 5, 0, 9, 1, 6, 0, 2, 0, 5, 6, 7, 9, 5, 3, 1, 8, 7, 6, 5, 0, 9, 1, 0, 2, 1, 10, 9, 0, 3, 2, 1, 5, 0, 6, 1, 5, 9, 0, 2, 1, 5, 6, 9, 2, 3, 10]

/-- dense word of `y` -/
@[expose] def wy : List Native.Gen := pairsWord (CFSG.LeanEval.Ore.M.pairsOf yw)
/-- dense word of `g` -/
@[expose] def wg : List Native.Gen := pairsWord (CFSG.LeanEval.Ore.M.pairsOf gw)

@[expose] def l0 : List Native.Gen := wy ++ wg
@[expose] def r0 : List Native.Gen := wg ++ (List.replicate 3 wy).flatten
@[expose] def l1 : List Native.Gen := (List.replicate 17 wy).flatten
@[expose] def r1 : List Native.Gen := []
@[expose] def l2 : List Native.Gen := wy
@[expose] def r2 : List Native.Gen := []

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1)]
  l ++ l ++ l ++ [(l2, r2)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W17
