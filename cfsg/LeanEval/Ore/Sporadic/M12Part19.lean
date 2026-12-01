module

public import LeanEval.Ore.Sporadic.M12Cert

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.Sporadic.M12Cert

@[expose] def chunk19 : List ℕ := [120000,652407,119654,283380,148291,483483,172643,549206,140194,5588,155716,193164,213870,21236,34184,118814,282653,369687,308646,1049,110864,541843,790848,185211,107668,21877,251301,29866,119147,58612,186,65657,271153,128253,41804,122949,176411,4947,328889,0]

theorem part19 : chunkRes 12 tabs W 8840284974312 chunk19 = some 8842413667692 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.M12Cert
