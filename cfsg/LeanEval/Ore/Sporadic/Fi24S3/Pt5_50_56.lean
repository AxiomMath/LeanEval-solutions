module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_50_56
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL5_50_56_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_56.getD 0 []) (qL5_50_56.getD 1 0) = qL5_50_56.getD 0 0 := by decide +kernel

theorem stL5_50_56_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_56.getD 1 []) (qL5_50_56.getD 2 0) = qL5_50_56.getD 1 0 := by decide +kernel

theorem stL5_50_56_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_56.getD 2 []) (qL5_50_56.getD 3 0) = qL5_50_56.getD 2 0 := by decide +kernel

theorem stL5_50_56_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_56.getD 3 []) (qL5_50_56.getD 4 0) = qL5_50_56.getD 3 0 := by decide +kernel

theorem stL5_50_56_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_56.getD 4 []) (qL5_50_56.getD 5 0) = qL5_50_56.getD 4 0 := by decide +kernel

theorem stL5_50_56_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_56.getD 5 []) (qL5_50_56.getD 6 0) = qL5_50_56.getD 5 0 := by decide +kernel

theorem stL5_50_56_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_56.getD 6 []) (qL5_50_56.getD 7 0) = qL5_50_56.getD 6 0 := by decide +kernel

theorem stL5_50_56_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_56.getD 7 []) (qL5_50_56.getD 8 0) = qL5_50_56.getD 7 0 := by decide +kernel

theorem stR5_50_56_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_50_56.getD 0 []) (qR5_50_56.getD 1 0) = qR5_50_56.getD 0 0 := by decide +kernel

theorem stR5_50_56_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_50_56.getD 1 []) (qR5_50_56.getD 2 0) = qR5_50_56.getD 1 0 := by decide +kernel

theorem evL5_50_56 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_50_56 ++ LWL_50_56) 186844 = qL5_50_56.getD 0 0 := by
  have hlen : csL_50_56.length = 8 := by decide +kernel
  have hfl : csL_50_56.flatten = XZ_50_56 ++ LWL_50_56 := by decide +kernel
  have hq : qL5_50_56.getD 8 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_50_56 (fun k => qL5_50_56.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_50_56_0, stL5_50_56_1, stL5_50_56_2, stL5_50_56_3, stL5_50_56_4, stL5_50_56_5, stL5_50_56_6, stL5_50_56_7])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_50_56 : apF (letN CFSG.KD.Fi24Net.NW) (G_50_56 ++ XZ_50_56) 186844 = qR5_50_56.getD 0 0 := by
  have hlen : csR_50_56.length = 2 := by decide +kernel
  have hfl : csR_50_56.flatten = G_50_56 ++ XZ_50_56 := by decide +kernel
  have hq : qR5_50_56.getD 2 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_50_56 (fun k => qR5_50_56.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_50_56_0, stR5_50_56_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_50_56 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_50_56 ++ LWL_50_56) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_50_56 ++ XZ_50_56) 186844 := by
  rw [evL5_50_56, evR5_50_56]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
