module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_68_75
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_68_75_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 0 []) (qL5_68_75.getD 1 0) = qL5_68_75.getD 0 0 := by decide +kernel

theorem stL5_68_75_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 1 []) (qL5_68_75.getD 2 0) = qL5_68_75.getD 1 0 := by decide +kernel

theorem stL5_68_75_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 2 []) (qL5_68_75.getD 3 0) = qL5_68_75.getD 2 0 := by decide +kernel

theorem stL5_68_75_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 3 []) (qL5_68_75.getD 4 0) = qL5_68_75.getD 3 0 := by decide +kernel

theorem stL5_68_75_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 4 []) (qL5_68_75.getD 5 0) = qL5_68_75.getD 4 0 := by decide +kernel

theorem stL5_68_75_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 5 []) (qL5_68_75.getD 6 0) = qL5_68_75.getD 5 0 := by decide +kernel

theorem stL5_68_75_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 6 []) (qL5_68_75.getD 7 0) = qL5_68_75.getD 6 0 := by decide +kernel

theorem stL5_68_75_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 7 []) (qL5_68_75.getD 8 0) = qL5_68_75.getD 7 0 := by decide +kernel

theorem stL5_68_75_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 8 []) (qL5_68_75.getD 9 0) = qL5_68_75.getD 8 0 := by decide +kernel

theorem stL5_68_75_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 9 []) (qL5_68_75.getD 10 0) = qL5_68_75.getD 9 0 := by decide +kernel

theorem stL5_68_75_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 10 []) (qL5_68_75.getD 11 0) = qL5_68_75.getD 10 0 := by decide +kernel

theorem stL5_68_75_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 11 []) (qL5_68_75.getD 12 0) = qL5_68_75.getD 11 0 := by decide +kernel

theorem stL5_68_75_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_68_75.getD 12 []) (qL5_68_75.getD 13 0) = qL5_68_75.getD 12 0 := by decide +kernel

theorem stR5_68_75_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_68_75.getD 0 []) (qR5_68_75.getD 1 0) = qR5_68_75.getD 0 0 := by decide +kernel

theorem stR5_68_75_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_68_75.getD 1 []) (qR5_68_75.getD 2 0) = qR5_68_75.getD 1 0 := by decide +kernel

theorem stR5_68_75_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_68_75.getD 2 []) (qR5_68_75.getD 3 0) = qR5_68_75.getD 2 0 := by decide +kernel

theorem evL5_68_75 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_68_75 ++ LWL_68_75) 186844 = qL5_68_75.getD 0 0 := by
  have hlen : csL_68_75.length = 13 := by decide +kernel
  have hfl : csL_68_75.flatten = XZ_68_75 ++ LWL_68_75 := by decide +kernel
  have hq : qL5_68_75.getD 13 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_68_75 (fun k => qL5_68_75.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_68_75_0, stL5_68_75_1, stL5_68_75_2, stL5_68_75_3, stL5_68_75_4, stL5_68_75_5, stL5_68_75_6, stL5_68_75_7, stL5_68_75_8, stL5_68_75_9, stL5_68_75_10, stL5_68_75_11, stL5_68_75_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_68_75 : apF (letN CFSG.KD.Fi24Net.NW) (G_68_75 ++ XZ_68_75) 186844 = qR5_68_75.getD 0 0 := by
  have hlen : csR_68_75.length = 3 := by decide +kernel
  have hfl : csR_68_75.flatten = G_68_75 ++ XZ_68_75 := by decide +kernel
  have hq : qR5_68_75.getD 3 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_68_75 (fun k => qR5_68_75.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_68_75_0, stR5_68_75_1, stR5_68_75_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_68_75 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_68_75 ++ LWL_68_75) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_68_75 ++ XZ_68_75) 186844 := by
  rw [evL5_68_75, evR5_68_75]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
