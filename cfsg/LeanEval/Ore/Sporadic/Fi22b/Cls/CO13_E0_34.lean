module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem esl_13_0_34 : subPart (cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13) 4 1 [((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).TR (((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).off 0 + ((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).pos 0 7)] [((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).TRI (((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).off 0 + ((cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13)).pos 0 7)] 1718 100 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
