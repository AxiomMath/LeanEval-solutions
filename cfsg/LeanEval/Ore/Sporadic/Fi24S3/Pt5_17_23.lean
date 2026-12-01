module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_17_23
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_17_23_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 0 []) (qL5_17_23.getD 1 0) = qL5_17_23.getD 0 0 := by decide +kernel

theorem stL5_17_23_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 1 []) (qL5_17_23.getD 2 0) = qL5_17_23.getD 1 0 := by decide +kernel

theorem stL5_17_23_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 2 []) (qL5_17_23.getD 3 0) = qL5_17_23.getD 2 0 := by decide +kernel

theorem stL5_17_23_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 3 []) (qL5_17_23.getD 4 0) = qL5_17_23.getD 3 0 := by decide +kernel

theorem stL5_17_23_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 4 []) (qL5_17_23.getD 5 0) = qL5_17_23.getD 4 0 := by decide +kernel

theorem stL5_17_23_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 5 []) (qL5_17_23.getD 6 0) = qL5_17_23.getD 5 0 := by decide +kernel

theorem stR5_17_23_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_17_23.getD 0 []) (qR5_17_23.getD 1 0) = qR5_17_23.getD 0 0 := by decide +kernel

theorem stR5_17_23_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_17_23.getD 1 []) (qR5_17_23.getD 2 0) = qR5_17_23.getD 1 0 := by decide +kernel

theorem stR5_17_23_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_17_23.getD 2 []) (qR5_17_23.getD 3 0) = qR5_17_23.getD 2 0 := by decide +kernel

theorem evL5_17_23 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_17_23 ++ LWL_17_23) 186844 = qL5_17_23.getD 0 0 := by
  have hlen : csL_17_23.length = 6 := by decide +kernel
  have hfl : csL_17_23.flatten = XZ_17_23 ++ LWL_17_23 := by decide +kernel
  have hq : qL5_17_23.getD 6 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_17_23 (fun k => qL5_17_23.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_17_23_0, stL5_17_23_1, stL5_17_23_2, stL5_17_23_3, stL5_17_23_4, stL5_17_23_5])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_17_23 : apF (letN CFSG.KD.Fi24Net.NW) (G_17_23 ++ XZ_17_23) 186844 = qR5_17_23.getD 0 0 := by
  have hlen : csR_17_23.length = 3 := by decide +kernel
  have hfl : csR_17_23.flatten = G_17_23 ++ XZ_17_23 := by decide +kernel
  have hq : qR5_17_23.getD 3 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_17_23 (fun k => qR5_17_23.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_17_23_0, stR5_17_23_1, stR5_17_23_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_17_23 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_17_23 ++ LWL_17_23) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_17_23 ++ XZ_17_23) 186844 := by
  rw [evL5_17_23, evR5_17_23]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
