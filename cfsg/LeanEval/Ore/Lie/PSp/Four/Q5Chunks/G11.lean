module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C440
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C441
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C442
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C443
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C444
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C445
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C446
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C447
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C448
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C449
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C450
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C451
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C452
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C453
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C454
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C455
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C456
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C457
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C458
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C459
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C460
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C461
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C462
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C463
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C464
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C465
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C466
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C467

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp11 : List (ℕ × ℕ × ℕ) := [(10000, X440, lo441), (10000, X441, lo442), (10000, X442, lo443), (10000, X443, lo444), (10000, X444, lo445), (10000, X445, lo446), (10000, X446, lo447), (10000, X447, lo448), (10000, X448, lo449), (10000, X449, lo450), (10000, X450, lo451), (10000, X451, lo452), (10000, X452, lo453), (10000, X453, lo454), (10000, X454, lo455), (10000, X455, lo456), (10000, X456, lo457), (10000, X457, lo458), (10000, X458, lo459), (10000, X459, lo460), (10000, X460, lo461), (10000, X461, lo462), (10000, X462, lo463), (10000, X463, lo464), (10000, X464, lo465), (10000, X465, lo466), (10000, X466, lo467), (10000, X467, lo468)]

theorem grp11_ok : ChunksValid (itemsA2 D p d w s S T W) grp11 lo440 :=
  ⟨chunk440, by decide +kernel, chunk441, by decide +kernel, chunk442, by decide +kernel, chunk443, by decide +kernel, chunk444, by decide +kernel, chunk445, by decide +kernel, chunk446, by decide +kernel, chunk447, by decide +kernel, chunk448, by decide +kernel, chunk449, by decide +kernel, chunk450, by decide +kernel, chunk451, by decide +kernel, chunk452, by decide +kernel, chunk453, by decide +kernel, chunk454, by decide +kernel, chunk455, by decide +kernel, chunk456, by decide +kernel, chunk457, by decide +kernel, chunk458, by decide +kernel, chunk459, by decide +kernel, chunk460, by decide +kernel, chunk461, by decide +kernel, chunk462, by decide +kernel, chunk463, by decide +kernel, chunk464, by decide +kernel, chunk465, by decide +kernel, chunk466, by decide +kernel, chunk467, by decide +kernel, trivial⟩

theorem grp11_last : lastLo grp11 lo440 = lo468 := by decide +kernel

theorem grp11_sum : (grp11.map (·.1)).sum = 280000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
