module

public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.nall
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.oall
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.fall

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem thirdChk : ThirdChk := ⟨nodes_of tha_n, out_of tha_o, fix_of tha_f⟩

end CFSG.LeanEval.Ore.Fi24S
