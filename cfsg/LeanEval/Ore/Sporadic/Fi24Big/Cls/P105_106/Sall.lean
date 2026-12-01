module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Sgrp_12

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P105_106_scan : (P105_106_cfg.Ts 0 P105_106_cfg.E.idC).all (okP P105_106_cfg) = true := by
  refine all_of_slices _ 512 600 _ (by decide +kernel) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 80) ∨ (80 ≤ j ∧ j < 120) ∨ (120 ≤ j ∧ j < 160) ∨ (160 ≤ j ∧ j < 200) ∨ (200 ≤ j ∧ j < 240) ∨ (240 ≤ j ∧ j < 280) ∨ (280 ≤ j ∧ j < 320) ∨ (320 ≤ j ∧ j < 360) ∨ (360 ≤ j ∧ j < 400) ∨ (400 ≤ j ∧ j < 440) ∨ (440 ≤ j ∧ j < 480) ∨ (480 ≤ j ∧ j < 512) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact P105_106_scan_g0 j (by omega) (by omega)
  · exact P105_106_scan_g1 j (by omega) (by omega)
  · exact P105_106_scan_g2 j (by omega) (by omega)
  · exact P105_106_scan_g3 j (by omega) (by omega)
  · exact P105_106_scan_g4 j (by omega) (by omega)
  · exact P105_106_scan_g5 j (by omega) (by omega)
  · exact P105_106_scan_g6 j (by omega) (by omega)
  · exact P105_106_scan_g7 j (by omega) (by omega)
  · exact P105_106_scan_g8 j (by omega) (by omega)
  · exact P105_106_scan_g9 j (by omega) (by omega)
  · exact P105_106_scan_g10 j (by omega) (by omega)
  · exact P105_106_scan_g11 j (by omega) (by omega)
  · exact P105_106_scan_g12 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
