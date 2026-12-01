module

public import LeanEval.Ore.Sporadic.HNFix.Data
public import LeanEval.Ore.Sporadic.FixKit.Defs
import CFSG.Certificates.Kernel.Common.Benes

public section

namespace FixKit.HN

open FixKit

#kc_benes FixKit.HN M 0 2 21 fun _ c => colPlK 21 1140000 64 Ore.HNFix.raw c

end FixKit.HN
