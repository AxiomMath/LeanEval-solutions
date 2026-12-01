module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Sgrp_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Sgrp_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Sgrp_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Sgrp_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Sgrp_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Sgrp_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Sgrp_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Sgrp_7

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P100_101_scan : (P100_101_cfg.Ts 0 P100_101_cfg.E.idC).all (okP P100_101_cfg) = true := by
  refine all_of_slices _ 307 1000 _ (by decide +kernel) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 80) ∨ (80 ≤ j ∧ j < 120) ∨ (120 ≤ j ∧ j < 160) ∨ (160 ≤ j ∧ j < 200) ∨ (200 ≤ j ∧ j < 240) ∨ (240 ≤ j ∧ j < 280) ∨ (280 ≤ j ∧ j < 307) := by omega
  rcases this with h | h | h | h | h | h | h | h
  · exact P100_101_scan_g0 j (by omega) (by omega)
  · exact P100_101_scan_g1 j (by omega) (by omega)
  · exact P100_101_scan_g2 j (by omega) (by omega)
  · exact P100_101_scan_g3 j (by omega) (by omega)
  · exact P100_101_scan_g4 j (by omega) (by omega)
  · exact P100_101_scan_g5 j (by omega) (by omega)
  · exact P100_101_scan_g6 j (by omega) (by omega)
  · exact P100_101_scan_g7 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
