module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W119

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

/-- a word of length 6 in the Monster generators whose element has order 119 -/
@[expose] def wy : List Native.Gen := [.xi, .perm #[6, 7, 0, 1, 10, 13, 11, 12, 8, 14, 15, 9, 20, 21, 18, 19, 4, 2, 3, 5, 22, 17, 23, 16], .tau, .perm #[0, 6, 20, 21, 1, 7, 19, 18, 2, 5, 14, 15, 4, 3, 9, 8, 10, 12, 17, 22, 11, 13, 23, 16], .perm #[17, 18, 2, 3, 0, 1, 16, 19, 4, 6, 8, 11, 9, 10, 7, 5, 23, 21, 14, 15, 12, 13, 20, 22], .perm #[10, 1, 3, 2, 21, 16, 15, 5, 23, 12, 6, 17, 20, 7, 19, 13, 22, 18, 14, 4, 0, 11, 8, 9]]

@[expose] def l0 : List Native.Gen := (List.replicate 119 wy).flatten
@[expose] def r0 : List Native.Gen := []
@[expose] def l1 : List Native.Gen := (List.replicate 17 wy).flatten
@[expose] def r1 : List Native.Gen := []
@[expose] def l2 : List Native.Gen := (List.replicate 7 wy).flatten
@[expose] def r2 : List Native.Gen := []

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l0, r0), (l0, r0), (l1, r1), (l2, r2)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W119
