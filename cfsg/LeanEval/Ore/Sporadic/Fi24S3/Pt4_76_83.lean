module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_76_83
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_76_83_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_76_83.getD 0 []) (qL4_76_83.getD 1 0) = qL4_76_83.getD 0 0 := by decide +kernel

theorem stL4_76_83_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_76_83.getD 1 []) (qL4_76_83.getD 2 0) = qL4_76_83.getD 1 0 := by decide +kernel

theorem stL4_76_83_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_76_83.getD 2 []) (qL4_76_83.getD 3 0) = qL4_76_83.getD 2 0 := by decide +kernel

theorem stL4_76_83_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_76_83.getD 3 []) (qL4_76_83.getD 4 0) = qL4_76_83.getD 3 0 := by decide +kernel

theorem stL4_76_83_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_76_83.getD 4 []) (qL4_76_83.getD 5 0) = qL4_76_83.getD 4 0 := by decide +kernel

theorem stL4_76_83_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_76_83.getD 5 []) (qL4_76_83.getD 6 0) = qL4_76_83.getD 5 0 := by decide +kernel

theorem stL4_76_83_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_76_83.getD 6 []) (qL4_76_83.getD 7 0) = qL4_76_83.getD 6 0 := by decide +kernel

theorem stL4_76_83_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_76_83.getD 7 []) (qL4_76_83.getD 8 0) = qL4_76_83.getD 7 0 := by decide +kernel

theorem stL4_76_83_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_76_83.getD 8 []) (qL4_76_83.getD 9 0) = qL4_76_83.getD 8 0 := by decide +kernel

theorem stR4_76_83_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_76_83.getD 0 []) (qR4_76_83.getD 1 0) = qR4_76_83.getD 0 0 := by decide +kernel

theorem stR4_76_83_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_76_83.getD 1 []) (qR4_76_83.getD 2 0) = qR4_76_83.getD 1 0 := by decide +kernel

theorem stR4_76_83_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_76_83.getD 2 []) (qR4_76_83.getD 3 0) = qR4_76_83.getD 2 0 := by decide +kernel

theorem evL4_76_83 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_76_83 ++ LWL_76_83) 266275 = qL4_76_83.getD 0 0 := by
  have hlen : csL_76_83.length = 9 := by decide +kernel
  have hfl : csL_76_83.flatten = XZ_76_83 ++ LWL_76_83 := by decide +kernel
  have hq : qL4_76_83.getD 9 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_76_83 (fun k => qL4_76_83.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_76_83_0, stL4_76_83_1, stL4_76_83_2, stL4_76_83_3, stL4_76_83_4, stL4_76_83_5, stL4_76_83_6, stL4_76_83_7, stL4_76_83_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_76_83 : apF (letN CFSG.KD.Fi24Net.NW) (G_76_83 ++ XZ_76_83) 266275 = qR4_76_83.getD 0 0 := by
  have hlen : csR_76_83.length = 3 := by decide +kernel
  have hfl : csR_76_83.flatten = G_76_83 ++ XZ_76_83 := by decide +kernel
  have hq : qR4_76_83.getD 3 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_76_83 (fun k => qR4_76_83.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_76_83_0, stR4_76_83_1, stR4_76_83_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_76_83 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_76_83 ++ LWL_76_83) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_76_83 ++ XZ_76_83) 266275 := by
  rw [evL4_76_83, evR4_76_83]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
