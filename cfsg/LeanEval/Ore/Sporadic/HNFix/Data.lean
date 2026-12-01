module

public import CFSG.Sporadic.HNSchreier.ArchiveGiantData
public import LeanEval.Ore.Sporadic.HNFix.Defs
import LeanEval.Ore.Sporadic.HNFix.GiantNat
import CFSG.Certificates.Kernel.Common.Benes

public section

#giant_nat Ore.HNFix.gN

namespace Ore.HNFix

@[expose] noncomputable def raw : Nat := Nat.shiftRight gN (nat_lit 96)

#kc_benes Ore.HNFix N 0 2 21 fun _ c => colPl raw c

end Ore.HNFix
