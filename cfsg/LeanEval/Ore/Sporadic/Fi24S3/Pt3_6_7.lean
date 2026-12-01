module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_6_7
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_6_7_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_6_7.getD 0 []) (qL3_6_7.getD 1 0) = qL3_6_7.getD 0 0 := by decide +kernel

theorem stL3_6_7_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_6_7.getD 1 []) (qL3_6_7.getD 2 0) = qL3_6_7.getD 1 0 := by decide +kernel

theorem stL3_6_7_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_6_7.getD 2 []) (qL3_6_7.getD 3 0) = qL3_6_7.getD 2 0 := by decide +kernel

theorem stL3_6_7_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_6_7.getD 3 []) (qL3_6_7.getD 4 0) = qL3_6_7.getD 3 0 := by decide +kernel

theorem stR3_6_7_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_6_7.getD 0 []) (qR3_6_7.getD 1 0) = qR3_6_7.getD 0 0 := by decide +kernel

theorem stR3_6_7_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_6_7.getD 1 []) (qR3_6_7.getD 2 0) = qR3_6_7.getD 1 0 := by decide +kernel

theorem stR3_6_7_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_6_7.getD 2 []) (qR3_6_7.getD 3 0) = qR3_6_7.getD 2 0 := by decide +kernel

theorem stR3_6_7_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_6_7.getD 3 []) (qR3_6_7.getD 4 0) = qR3_6_7.getD 3 0 := by decide +kernel

theorem evL3_6_7 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_6_7 ++ LWL_6_7) 221549 = qL3_6_7.getD 0 0 := by
  have hlen : csL_6_7.length = 4 := by decide +kernel
  have hfl : csL_6_7.flatten = XZ_6_7 ++ LWL_6_7 := by decide +kernel
  have hq : qL3_6_7.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_6_7 (fun k => qL3_6_7.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_6_7_0, stL3_6_7_1, stL3_6_7_2, stL3_6_7_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_6_7 : apF (letN CFSG.KD.Fi24Net.NW) (G_6_7 ++ XZ_6_7) 221549 = qR3_6_7.getD 0 0 := by
  have hlen : csR_6_7.length = 4 := by decide +kernel
  have hfl : csR_6_7.flatten = G_6_7 ++ XZ_6_7 := by decide +kernel
  have hq : qR3_6_7.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_6_7 (fun k => qR3_6_7.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_6_7_0, stR3_6_7_1, stR3_6_7_2, stR3_6_7_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_6_7 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_6_7 ++ LWL_6_7) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_6_7 ++ XZ_6_7) 221549 := by
  rw [evL3_6_7, evR3_6_7]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
