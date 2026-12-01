module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_10_11
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_10_11_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 0 []) (qL5_10_11.getD 1 0) = qL5_10_11.getD 0 0 := by decide +kernel

theorem stL5_10_11_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 1 []) (qL5_10_11.getD 2 0) = qL5_10_11.getD 1 0 := by decide +kernel

theorem stL5_10_11_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 2 []) (qL5_10_11.getD 3 0) = qL5_10_11.getD 2 0 := by decide +kernel

theorem stL5_10_11_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 3 []) (qL5_10_11.getD 4 0) = qL5_10_11.getD 3 0 := by decide +kernel

theorem stL5_10_11_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 4 []) (qL5_10_11.getD 5 0) = qL5_10_11.getD 4 0 := by decide +kernel

theorem stL5_10_11_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 5 []) (qL5_10_11.getD 6 0) = qL5_10_11.getD 5 0 := by decide +kernel

theorem stL5_10_11_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 6 []) (qL5_10_11.getD 7 0) = qL5_10_11.getD 6 0 := by decide +kernel

theorem stL5_10_11_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 7 []) (qL5_10_11.getD 8 0) = qL5_10_11.getD 7 0 := by decide +kernel

theorem stL5_10_11_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 8 []) (qL5_10_11.getD 9 0) = qL5_10_11.getD 8 0 := by decide +kernel

theorem stL5_10_11_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 9 []) (qL5_10_11.getD 10 0) = qL5_10_11.getD 9 0 := by decide +kernel

theorem stL5_10_11_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 10 []) (qL5_10_11.getD 11 0) = qL5_10_11.getD 10 0 := by decide +kernel

theorem stR5_10_11_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_10_11.getD 0 []) (qR5_10_11.getD 1 0) = qR5_10_11.getD 0 0 := by decide +kernel

theorem stR5_10_11_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_10_11.getD 1 []) (qR5_10_11.getD 2 0) = qR5_10_11.getD 1 0 := by decide +kernel

theorem stR5_10_11_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_10_11.getD 2 []) (qR5_10_11.getD 3 0) = qR5_10_11.getD 2 0 := by decide +kernel

theorem evL5_10_11 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_10_11 ++ LWL_10_11) 186844 = qL5_10_11.getD 0 0 := by
  have hlen : csL_10_11.length = 11 := by decide +kernel
  have hfl : csL_10_11.flatten = XZ_10_11 ++ LWL_10_11 := by decide +kernel
  have hq : qL5_10_11.getD 11 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_10_11 (fun k => qL5_10_11.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_10_11_0, stL5_10_11_1, stL5_10_11_2, stL5_10_11_3, stL5_10_11_4, stL5_10_11_5, stL5_10_11_6, stL5_10_11_7, stL5_10_11_8, stL5_10_11_9, stL5_10_11_10])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_10_11 : apF (letN CFSG.KD.Fi24Net.NW) (G_10_11 ++ XZ_10_11) 186844 = qR5_10_11.getD 0 0 := by
  have hlen : csR_10_11.length = 3 := by decide +kernel
  have hfl : csR_10_11.flatten = G_10_11 ++ XZ_10_11 := by decide +kernel
  have hq : qR5_10_11.getD 3 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_10_11 (fun k => qR5_10_11.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_10_11_0, stR5_10_11_1, stR5_10_11_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_10_11 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_10_11 ++ LWL_10_11) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_10_11 ++ XZ_10_11) 186844 := by
  rw [evL5_10_11, evR5_10_11]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
