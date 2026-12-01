module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_1_2
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_1_2_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 0 []) (qL3_1_2.getD 1 0) = qL3_1_2.getD 0 0 := by decide +kernel

theorem stL3_1_2_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 1 []) (qL3_1_2.getD 2 0) = qL3_1_2.getD 1 0 := by decide +kernel

theorem stL3_1_2_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 2 []) (qL3_1_2.getD 3 0) = qL3_1_2.getD 2 0 := by decide +kernel

theorem stL3_1_2_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 3 []) (qL3_1_2.getD 4 0) = qL3_1_2.getD 3 0 := by decide +kernel

theorem stR3_1_2_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_1_2.getD 0 []) (qR3_1_2.getD 1 0) = qR3_1_2.getD 0 0 := by decide +kernel

theorem stR3_1_2_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_1_2.getD 1 []) (qR3_1_2.getD 2 0) = qR3_1_2.getD 1 0 := by decide +kernel

theorem stR3_1_2_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_1_2.getD 2 []) (qR3_1_2.getD 3 0) = qR3_1_2.getD 2 0 := by decide +kernel

theorem evL3_1_2 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_1_2 ++ LWL_1_2) 221549 = qL3_1_2.getD 0 0 := by
  have hlen : csL_1_2.length = 4 := by decide +kernel
  have hfl : csL_1_2.flatten = XZ_1_2 ++ LWL_1_2 := by decide +kernel
  have hq : qL3_1_2.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_1_2 (fun k => qL3_1_2.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_1_2_0, stL3_1_2_1, stL3_1_2_2, stL3_1_2_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_1_2 : apF (letN CFSG.KD.Fi24Net.NW) (G_1_2 ++ XZ_1_2) 221549 = qR3_1_2.getD 0 0 := by
  have hlen : csR_1_2.length = 3 := by decide +kernel
  have hfl : csR_1_2.flatten = G_1_2 ++ XZ_1_2 := by decide +kernel
  have hq : qR3_1_2.getD 3 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_1_2 (fun k => qR3_1_2.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_1_2_0, stR3_1_2_1, stR3_1_2_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_1_2 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_1_2 ++ LWL_1_2) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_1_2 ++ XZ_1_2) 221549 := by
  rw [evL3_1_2, evR3_1_2]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
