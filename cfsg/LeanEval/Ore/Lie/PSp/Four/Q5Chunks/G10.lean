module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C400
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C401
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C402
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C403
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C404
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C405
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C406
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C407
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C408
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C409
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C410
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C411
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C412
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C413
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C414
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C415
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C416
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C417
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C418
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C419
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C420
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C421
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C422
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C423
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C424
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C425
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C426
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C427
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C428
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C429
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C430
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C431
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C432
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C433
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C434
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C435
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C436
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C437
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C438
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C439

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp10 : List (ℕ × ℕ × ℕ) := [(10000, X400, lo401), (10000, X401, lo402), (10000, X402, lo403), (10000, X403, lo404), (10000, X404, lo405), (10000, X405, lo406), (10000, X406, lo407), (10000, X407, lo408), (10000, X408, lo409), (10000, X409, lo410), (10000, X410, lo411), (10000, X411, lo412), (10000, X412, lo413), (10000, X413, lo414), (10000, X414, lo415), (10000, X415, lo416), (10000, X416, lo417), (10000, X417, lo418), (10000, X418, lo419), (10000, X419, lo420), (10000, X420, lo421), (10000, X421, lo422), (10000, X422, lo423), (10000, X423, lo424), (10000, X424, lo425), (10000, X425, lo426), (10000, X426, lo427), (10000, X427, lo428), (10000, X428, lo429), (10000, X429, lo430), (10000, X430, lo431), (10000, X431, lo432), (10000, X432, lo433), (10000, X433, lo434), (10000, X434, lo435), (10000, X435, lo436), (10000, X436, lo437), (10000, X437, lo438), (10000, X438, lo439), (10000, X439, lo440)]

theorem grp10_ok : ChunksValid (itemsA2 D p d w s S T W) grp10 lo400 :=
  ⟨chunk400, by decide +kernel, chunk401, by decide +kernel, chunk402, by decide +kernel, chunk403, by decide +kernel, chunk404, by decide +kernel, chunk405, by decide +kernel, chunk406, by decide +kernel, chunk407, by decide +kernel, chunk408, by decide +kernel, chunk409, by decide +kernel, chunk410, by decide +kernel, chunk411, by decide +kernel, chunk412, by decide +kernel, chunk413, by decide +kernel, chunk414, by decide +kernel, chunk415, by decide +kernel, chunk416, by decide +kernel, chunk417, by decide +kernel, chunk418, by decide +kernel, chunk419, by decide +kernel, chunk420, by decide +kernel, chunk421, by decide +kernel, chunk422, by decide +kernel, chunk423, by decide +kernel, chunk424, by decide +kernel, chunk425, by decide +kernel, chunk426, by decide +kernel, chunk427, by decide +kernel, chunk428, by decide +kernel, chunk429, by decide +kernel, chunk430, by decide +kernel, chunk431, by decide +kernel, chunk432, by decide +kernel, chunk433, by decide +kernel, chunk434, by decide +kernel, chunk435, by decide +kernel, chunk436, by decide +kernel, chunk437, by decide +kernel, chunk438, by decide +kernel, chunk439, by decide +kernel, trivial⟩

theorem grp10_last : lastLo grp10 lo400 = lo440 := by decide +kernel

theorem grp10_sum : (grp10.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
