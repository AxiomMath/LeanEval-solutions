module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_37_43
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_37_43_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 0 []) (qL1_37_43.getD 1 0) = qL1_37_43.getD 0 0 := by decide +kernel

theorem stL1_37_43_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 1 []) (qL1_37_43.getD 2 0) = qL1_37_43.getD 1 0 := by decide +kernel

theorem stL1_37_43_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 2 []) (qL1_37_43.getD 3 0) = qL1_37_43.getD 2 0 := by decide +kernel

theorem stL1_37_43_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 3 []) (qL1_37_43.getD 4 0) = qL1_37_43.getD 3 0 := by decide +kernel

theorem stL1_37_43_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 4 []) (qL1_37_43.getD 5 0) = qL1_37_43.getD 4 0 := by decide +kernel

theorem stL1_37_43_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 5 []) (qL1_37_43.getD 6 0) = qL1_37_43.getD 5 0 := by decide +kernel

theorem stL1_37_43_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 6 []) (qL1_37_43.getD 7 0) = qL1_37_43.getD 6 0 := by decide +kernel

theorem stL1_37_43_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 7 []) (qL1_37_43.getD 8 0) = qL1_37_43.getD 7 0 := by decide +kernel

theorem stL1_37_43_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 8 []) (qL1_37_43.getD 9 0) = qL1_37_43.getD 8 0 := by decide +kernel

theorem stL1_37_43_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 9 []) (qL1_37_43.getD 10 0) = qL1_37_43.getD 9 0 := by decide +kernel

theorem stL1_37_43_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 10 []) (qL1_37_43.getD 11 0) = qL1_37_43.getD 10 0 := by decide +kernel

theorem stL1_37_43_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 11 []) (qL1_37_43.getD 12 0) = qL1_37_43.getD 11 0 := by decide +kernel

theorem stR1_37_43_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_37_43.getD 0 []) (qR1_37_43.getD 1 0) = qR1_37_43.getD 0 0 := by decide +kernel

theorem stR1_37_43_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_37_43.getD 1 []) (qR1_37_43.getD 2 0) = qR1_37_43.getD 1 0 := by decide +kernel

theorem stR1_37_43_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_37_43.getD 2 []) (qR1_37_43.getD 3 0) = qR1_37_43.getD 2 0 := by decide +kernel

theorem evL1_37_43 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_37_43 ++ LWL_37_43) 305530 = qL1_37_43.getD 0 0 := by
  have hlen : csL_37_43.length = 12 := by decide +kernel
  have hfl : csL_37_43.flatten = XZ_37_43 ++ LWL_37_43 := by decide +kernel
  have hq : qL1_37_43.getD 12 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_37_43 (fun k => qL1_37_43.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_37_43_0, stL1_37_43_1, stL1_37_43_2, stL1_37_43_3, stL1_37_43_4, stL1_37_43_5, stL1_37_43_6, stL1_37_43_7, stL1_37_43_8, stL1_37_43_9, stL1_37_43_10, stL1_37_43_11])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_37_43 : apF (letN CFSG.KD.Fi24Net.NW) (G_37_43 ++ XZ_37_43) 305530 = qR1_37_43.getD 0 0 := by
  have hlen : csR_37_43.length = 3 := by decide +kernel
  have hfl : csR_37_43.flatten = G_37_43 ++ XZ_37_43 := by decide +kernel
  have hq : qR1_37_43.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_37_43 (fun k => qR1_37_43.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_37_43_0, stR1_37_43_1, stR1_37_43_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_37_43 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_37_43 ++ LWL_37_43) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_37_43 ++ XZ_37_43) 305530 := by
  rw [evL1_37_43, evR1_37_43]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
