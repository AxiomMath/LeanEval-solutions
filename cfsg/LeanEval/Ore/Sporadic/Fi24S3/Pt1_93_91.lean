module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_93_91
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_93_91_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 0 []) (qL1_93_91.getD 1 0) = qL1_93_91.getD 0 0 := by decide +kernel

theorem stL1_93_91_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 1 []) (qL1_93_91.getD 2 0) = qL1_93_91.getD 1 0 := by decide +kernel

theorem stL1_93_91_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 2 []) (qL1_93_91.getD 3 0) = qL1_93_91.getD 2 0 := by decide +kernel

theorem stL1_93_91_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 3 []) (qL1_93_91.getD 4 0) = qL1_93_91.getD 3 0 := by decide +kernel

theorem stL1_93_91_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 4 []) (qL1_93_91.getD 5 0) = qL1_93_91.getD 4 0 := by decide +kernel

theorem stL1_93_91_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 5 []) (qL1_93_91.getD 6 0) = qL1_93_91.getD 5 0 := by decide +kernel

theorem stL1_93_91_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 6 []) (qL1_93_91.getD 7 0) = qL1_93_91.getD 6 0 := by decide +kernel

theorem stL1_93_91_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 7 []) (qL1_93_91.getD 8 0) = qL1_93_91.getD 7 0 := by decide +kernel

theorem stL1_93_91_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 8 []) (qL1_93_91.getD 9 0) = qL1_93_91.getD 8 0 := by decide +kernel

theorem stL1_93_91_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 9 []) (qL1_93_91.getD 10 0) = qL1_93_91.getD 9 0 := by decide +kernel

theorem stR1_93_91_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_93_91.getD 0 []) (qR1_93_91.getD 1 0) = qR1_93_91.getD 0 0 := by decide +kernel

theorem stR1_93_91_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_93_91.getD 1 []) (qR1_93_91.getD 2 0) = qR1_93_91.getD 1 0 := by decide +kernel

theorem stR1_93_91_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_93_91.getD 2 []) (qR1_93_91.getD 3 0) = qR1_93_91.getD 2 0 := by decide +kernel

theorem evL1_93_91 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_93_91 ++ LWL_93_91) 305530 = qL1_93_91.getD 0 0 := by
  have hlen : csL_93_91.length = 10 := by decide +kernel
  have hfl : csL_93_91.flatten = XZ_93_91 ++ LWL_93_91 := by decide +kernel
  have hq : qL1_93_91.getD 10 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_93_91 (fun k => qL1_93_91.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_93_91_0, stL1_93_91_1, stL1_93_91_2, stL1_93_91_3, stL1_93_91_4, stL1_93_91_5, stL1_93_91_6, stL1_93_91_7, stL1_93_91_8, stL1_93_91_9])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_93_91 : apF (letN CFSG.KD.Fi24Net.NW) (G_93_91 ++ XZ_93_91) 305530 = qR1_93_91.getD 0 0 := by
  have hlen : csR_93_91.length = 3 := by decide +kernel
  have hfl : csR_93_91.flatten = G_93_91 ++ XZ_93_91 := by decide +kernel
  have hq : qR1_93_91.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_93_91 (fun k => qR1_93_91.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_93_91_0, stR1_93_91_1, stR1_93_91_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_93_91 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_93_91 ++ LWL_93_91) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_93_91 ++ XZ_93_91) 305530 := by
  rw [evL1_93_91, evR1_93_91]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
