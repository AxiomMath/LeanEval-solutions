module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W23

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := [.rho (false, 0, 60), .perm #[8, 5, 9, 4, 22, 16, 20, 19, 23, 18, 21, 17, 11, 6, 10, 7, 12, 13, 0, 1, 15, 3, 2, 14], .rho (false, 0, 2), .perm #[0, 6, 20, 21, 1, 7, 19, 18, 2, 5, 14, 15, 4, 3, 9, 8, 10, 12, 17, 22, 11, 13, 23, 16], .rho (false, 0, 18), .perm #[6, 2, 0, 1, 3, 4, 5, 7, 10, 19, 15, 22, 9, 16, 12, 21, 8, 17, 13, 20, 11, 18, 14, 23], .rho (false, 0, 48), .perm #[0, 4, 17, 21, 1, 5, 16, 20, 2, 6, 19, 23, 3, 7, 18, 22, 13, 8, 11, 10, 9, 12, 14, 15], .rho (false, 0, 54), .perm #[2, 4, 6, 5, 0, 1, 3, 7, 11, 22, 19, 14, 12, 17, 20, 9, 21, 8, 13, 16, 18, 15, 10, 23], .rho (false, 0, 435), .rho (false, 0, 545), .rho (false, 0, 2), .perm #[0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15, 20, 17, 18, 19, 16, 21, 23, 22], .rho (false, 0, 12), .perm #[0, 1, 3, 7, 9, 12, 20, 17, 2, 6, 5, 4, 16, 21, 13, 8, 14, 22, 11, 19, 23, 10, 15, 18], .rho (false, 0, 12), .perm #[0, 1, 3, 7, 9, 12, 20, 17, 2, 6, 5, 4, 16, 21, 13, 8, 14, 22, 11, 19, 23, 10, 15, 18], .rho (false, 0, 54), .perm #[0, 1, 2, 5, 11, 13, 19, 21, 3, 4, 6, 7, 20, 18, 12, 10, 14, 16, 8, 22, 17, 9, 15, 23], .rho (false, 0, 46), .perm #[0, 2, 3, 6, 10, 13, 18, 21, 1, 4, 7, 5, 23, 16, 15, 8, 12, 19, 11, 20, 17, 9, 14, 22], .rho (false, 0, 373)]
@[expose] def r0 : List Native.Gen := (l0.drop 11 ++ (List.replicate 12 (l0.take 11)).flatten)
@[expose] def l1 : List Native.Gen := (List.replicate 23 (l0.take 11)).flatten
@[expose] def r1 : List Native.Gen := []
@[expose] def l2 : List Native.Gen := [.tau] ++ (l0.take 11)
@[expose] def r2 : List Native.Gen := [.tau]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1)]
  l ++ l ++ l ++ [(l2, r2)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W23
