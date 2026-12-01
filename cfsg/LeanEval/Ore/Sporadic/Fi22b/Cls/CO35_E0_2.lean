module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem esl_35_0_2 : subPart (cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35) 4 1 [((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).TR (((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).off 0 + ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).pos 0 78)] [((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).TRI (((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).off 0 + ((cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35)).pos 0 78)] 332 204 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
