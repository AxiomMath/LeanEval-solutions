module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_75_81
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_75_81_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 0 []) (qL4_75_81.getD 1 0) = qL4_75_81.getD 0 0 := by decide +kernel

theorem stL4_75_81_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 1 []) (qL4_75_81.getD 2 0) = qL4_75_81.getD 1 0 := by decide +kernel

theorem stL4_75_81_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 2 []) (qL4_75_81.getD 3 0) = qL4_75_81.getD 2 0 := by decide +kernel

theorem stL4_75_81_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 3 []) (qL4_75_81.getD 4 0) = qL4_75_81.getD 3 0 := by decide +kernel

theorem stL4_75_81_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 4 []) (qL4_75_81.getD 5 0) = qL4_75_81.getD 4 0 := by decide +kernel

theorem stL4_75_81_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 5 []) (qL4_75_81.getD 6 0) = qL4_75_81.getD 5 0 := by decide +kernel

theorem stL4_75_81_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 6 []) (qL4_75_81.getD 7 0) = qL4_75_81.getD 6 0 := by decide +kernel

theorem stL4_75_81_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 7 []) (qL4_75_81.getD 8 0) = qL4_75_81.getD 7 0 := by decide +kernel

theorem stR4_75_81_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_75_81.getD 0 []) (qR4_75_81.getD 1 0) = qR4_75_81.getD 0 0 := by decide +kernel

theorem stR4_75_81_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_75_81.getD 1 []) (qR4_75_81.getD 2 0) = qR4_75_81.getD 1 0 := by decide +kernel

theorem stR4_75_81_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_75_81.getD 2 []) (qR4_75_81.getD 3 0) = qR4_75_81.getD 2 0 := by decide +kernel

theorem stR4_75_81_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_75_81.getD 3 []) (qR4_75_81.getD 4 0) = qR4_75_81.getD 3 0 := by decide +kernel

theorem evL4_75_81 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_75_81 ++ LWL_75_81) 266275 = qL4_75_81.getD 0 0 := by
  have hlen : csL_75_81.length = 8 := by decide +kernel
  have hfl : csL_75_81.flatten = XZ_75_81 ++ LWL_75_81 := by decide +kernel
  have hq : qL4_75_81.getD 8 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_75_81 (fun k => qL4_75_81.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_75_81_0, stL4_75_81_1, stL4_75_81_2, stL4_75_81_3, stL4_75_81_4, stL4_75_81_5, stL4_75_81_6, stL4_75_81_7])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_75_81 : apF (letN CFSG.KD.Fi24Net.NW) (G_75_81 ++ XZ_75_81) 266275 = qR4_75_81.getD 0 0 := by
  have hlen : csR_75_81.length = 4 := by decide +kernel
  have hfl : csR_75_81.flatten = G_75_81 ++ XZ_75_81 := by decide +kernel
  have hq : qR4_75_81.getD 4 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_75_81 (fun k => qR4_75_81.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_75_81_0, stR4_75_81_1, stR4_75_81_2, stR4_75_81_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_75_81 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_75_81 ++ LWL_75_81) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_75_81 ++ XZ_75_81) 266275 := by
  rw [evL4_75_81, evR4_75_81]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
