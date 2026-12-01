module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitData


public section

namespace CFSG.LeanEval.Ore.ThreeFpf

set_option maxRecDepth 100000 in
theorem wB3_0 : (wB3.getD 0 WEntry.dflt).okS srcWordB := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wB3_1 : (wB3.getD 1 WEntry.dflt).okS srcWordB := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wB3_2 : (wB3.getD 2 WEntry.dflt).okS srcWordB := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wB3_3 : (wB3.getD 3 WEntry.dflt).okS srcWordB := by
  decide +kernel

end CFSG.LeanEval.Ore.ThreeFpf
