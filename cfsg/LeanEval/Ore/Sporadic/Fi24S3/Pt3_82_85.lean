module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_82_85
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL3_82_85_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_85.getD 0 []) (qL3_82_85.getD 1 0) = qL3_82_85.getD 0 0 := by decide +kernel

theorem stL3_82_85_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_85.getD 1 []) (qL3_82_85.getD 2 0) = qL3_82_85.getD 1 0 := by decide +kernel

theorem stL3_82_85_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_85.getD 2 []) (qL3_82_85.getD 3 0) = qL3_82_85.getD 2 0 := by decide +kernel

theorem stL3_82_85_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_85.getD 3 []) (qL3_82_85.getD 4 0) = qL3_82_85.getD 3 0 := by decide +kernel

theorem stL3_82_85_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_85.getD 4 []) (qL3_82_85.getD 5 0) = qL3_82_85.getD 4 0 := by decide +kernel

theorem stL3_82_85_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_85.getD 5 []) (qL3_82_85.getD 6 0) = qL3_82_85.getD 5 0 := by decide +kernel

theorem stL3_82_85_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_85.getD 6 []) (qL3_82_85.getD 7 0) = qL3_82_85.getD 6 0 := by decide +kernel

theorem stL3_82_85_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_85.getD 7 []) (qL3_82_85.getD 8 0) = qL3_82_85.getD 7 0 := by decide +kernel

theorem stL3_82_85_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_85.getD 8 []) (qL3_82_85.getD 9 0) = qL3_82_85.getD 8 0 := by decide +kernel

theorem stR3_82_85_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_82_85.getD 0 []) (qR3_82_85.getD 1 0) = qR3_82_85.getD 0 0 := by decide +kernel

theorem stR3_82_85_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_82_85.getD 1 []) (qR3_82_85.getD 2 0) = qR3_82_85.getD 1 0 := by decide +kernel

theorem evL3_82_85 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_82_85 ++ LWL_82_85) 221549 = qL3_82_85.getD 0 0 := by
  have hlen : csL_82_85.length = 9 := by decide +kernel
  have hfl : csL_82_85.flatten = XZ_82_85 ++ LWL_82_85 := by decide +kernel
  have hq : qL3_82_85.getD 9 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_82_85 (fun k => qL3_82_85.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_82_85_0, stL3_82_85_1, stL3_82_85_2, stL3_82_85_3, stL3_82_85_4, stL3_82_85_5, stL3_82_85_6, stL3_82_85_7, stL3_82_85_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_82_85 : apF (letN CFSG.KD.Fi24Net.NW) (G_82_85 ++ XZ_82_85) 221549 = qR3_82_85.getD 0 0 := by
  have hlen : csR_82_85.length = 2 := by decide +kernel
  have hfl : csR_82_85.flatten = G_82_85 ++ XZ_82_85 := by decide +kernel
  have hq : qR3_82_85.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_82_85 (fun k => qR3_82_85.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_82_85_0, stR3_82_85_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_82_85 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_82_85 ++ LWL_82_85) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_82_85 ++ XZ_82_85) 221549 := by
  rw [evL3_82_85, evR3_82_85]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
