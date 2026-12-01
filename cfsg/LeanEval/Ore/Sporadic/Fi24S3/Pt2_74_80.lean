module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_74_80
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL2_74_80_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 0 []) (qL2_74_80.getD 1 0) = qL2_74_80.getD 0 0 := by decide +kernel

theorem stL2_74_80_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 1 []) (qL2_74_80.getD 2 0) = qL2_74_80.getD 1 0 := by decide +kernel

theorem stL2_74_80_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 2 []) (qL2_74_80.getD 3 0) = qL2_74_80.getD 2 0 := by decide +kernel

theorem stL2_74_80_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 3 []) (qL2_74_80.getD 4 0) = qL2_74_80.getD 3 0 := by decide +kernel

theorem stL2_74_80_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 4 []) (qL2_74_80.getD 5 0) = qL2_74_80.getD 4 0 := by decide +kernel

theorem stL2_74_80_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 5 []) (qL2_74_80.getD 6 0) = qL2_74_80.getD 5 0 := by decide +kernel

theorem stL2_74_80_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 6 []) (qL2_74_80.getD 7 0) = qL2_74_80.getD 6 0 := by decide +kernel

theorem stL2_74_80_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 7 []) (qL2_74_80.getD 8 0) = qL2_74_80.getD 7 0 := by decide +kernel

theorem stL2_74_80_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 8 []) (qL2_74_80.getD 9 0) = qL2_74_80.getD 8 0 := by decide +kernel

theorem stL2_74_80_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 9 []) (qL2_74_80.getD 10 0) = qL2_74_80.getD 9 0 := by decide +kernel

theorem stL2_74_80_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 10 []) (qL2_74_80.getD 11 0) = qL2_74_80.getD 10 0 := by decide +kernel

theorem stL2_74_80_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 11 []) (qL2_74_80.getD 12 0) = qL2_74_80.getD 11 0 := by decide +kernel

theorem stL2_74_80_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_74_80.getD 12 []) (qL2_74_80.getD 13 0) = qL2_74_80.getD 12 0 := by decide +kernel

theorem stR2_74_80_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_74_80.getD 0 []) (qR2_74_80.getD 1 0) = qR2_74_80.getD 0 0 := by decide +kernel

theorem stR2_74_80_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_74_80.getD 1 []) (qR2_74_80.getD 2 0) = qR2_74_80.getD 1 0 := by decide +kernel

theorem evL2_74_80 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_74_80 ++ LWL_74_80) 5604 = qL2_74_80.getD 0 0 := by
  have hlen : csL_74_80.length = 13 := by decide +kernel
  have hfl : csL_74_80.flatten = XZ_74_80 ++ LWL_74_80 := by decide +kernel
  have hq : qL2_74_80.getD 13 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_74_80 (fun k => qL2_74_80.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_74_80_0, stL2_74_80_1, stL2_74_80_2, stL2_74_80_3, stL2_74_80_4, stL2_74_80_5, stL2_74_80_6, stL2_74_80_7, stL2_74_80_8, stL2_74_80_9, stL2_74_80_10, stL2_74_80_11, stL2_74_80_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_74_80 : apF (letN CFSG.KD.Fi24Net.NW) (G_74_80 ++ XZ_74_80) 5604 = qR2_74_80.getD 0 0 := by
  have hlen : csR_74_80.length = 2 := by decide +kernel
  have hfl : csR_74_80.flatten = G_74_80 ++ XZ_74_80 := by decide +kernel
  have hq : qR2_74_80.getD 2 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_74_80 (fun k => qR2_74_80.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_74_80_0, stR2_74_80_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_74_80 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_74_80 ++ LWL_74_80) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_74_80 ++ XZ_74_80) 5604 := by
  rw [evL2_74_80, evR2_74_80]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
