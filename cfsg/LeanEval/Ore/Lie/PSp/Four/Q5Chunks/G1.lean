module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C40
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C41
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C42
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C43
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C44
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C45
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C46
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C47
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C48
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C49
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C50
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C51
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C52
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C53
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C54
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C55
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C56
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C57
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C58
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C59
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C60
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C61
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C62
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C63
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C64
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C65
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C66
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C67
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C68
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C69
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C70
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C71
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C72
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C73
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C74
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C75
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C76
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C77
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C78
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C79

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp1 : List (ℕ × ℕ × ℕ) := [(10000, X40, lo41), (10000, X41, lo42), (10000, X42, lo43), (10000, X43, lo44), (10000, X44, lo45), (10000, X45, lo46), (10000, X46, lo47), (10000, X47, lo48), (10000, X48, lo49), (10000, X49, lo50), (10000, X50, lo51), (10000, X51, lo52), (10000, X52, lo53), (10000, X53, lo54), (10000, X54, lo55), (10000, X55, lo56), (10000, X56, lo57), (10000, X57, lo58), (10000, X58, lo59), (10000, X59, lo60), (10000, X60, lo61), (10000, X61, lo62), (10000, X62, lo63), (10000, X63, lo64), (10000, X64, lo65), (10000, X65, lo66), (10000, X66, lo67), (10000, X67, lo68), (10000, X68, lo69), (10000, X69, lo70), (10000, X70, lo71), (10000, X71, lo72), (10000, X72, lo73), (10000, X73, lo74), (10000, X74, lo75), (10000, X75, lo76), (10000, X76, lo77), (10000, X77, lo78), (10000, X78, lo79), (10000, X79, lo80)]

theorem grp1_ok : ChunksValid (itemsA2 D p d w s S T W) grp1 lo40 :=
  ⟨chunk40, by decide +kernel, chunk41, by decide +kernel, chunk42, by decide +kernel, chunk43, by decide +kernel, chunk44, by decide +kernel, chunk45, by decide +kernel, chunk46, by decide +kernel, chunk47, by decide +kernel, chunk48, by decide +kernel, chunk49, by decide +kernel, chunk50, by decide +kernel, chunk51, by decide +kernel, chunk52, by decide +kernel, chunk53, by decide +kernel, chunk54, by decide +kernel, chunk55, by decide +kernel, chunk56, by decide +kernel, chunk57, by decide +kernel, chunk58, by decide +kernel, chunk59, by decide +kernel, chunk60, by decide +kernel, chunk61, by decide +kernel, chunk62, by decide +kernel, chunk63, by decide +kernel, chunk64, by decide +kernel, chunk65, by decide +kernel, chunk66, by decide +kernel, chunk67, by decide +kernel, chunk68, by decide +kernel, chunk69, by decide +kernel, chunk70, by decide +kernel, chunk71, by decide +kernel, chunk72, by decide +kernel, chunk73, by decide +kernel, chunk74, by decide +kernel, chunk75, by decide +kernel, chunk76, by decide +kernel, chunk77, by decide +kernel, chunk78, by decide +kernel, chunk79, by decide +kernel, trivial⟩

theorem grp1_last : lastLo grp1 lo40 = lo80 := by decide +kernel

theorem grp1_sum : (grp1.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
