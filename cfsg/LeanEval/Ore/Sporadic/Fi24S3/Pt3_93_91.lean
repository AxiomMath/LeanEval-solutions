module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_93_91
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_93_91_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 0 []) (qL3_93_91.getD 1 0) = qL3_93_91.getD 0 0 := by decide +kernel

theorem stL3_93_91_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 1 []) (qL3_93_91.getD 2 0) = qL3_93_91.getD 1 0 := by decide +kernel

theorem stL3_93_91_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 2 []) (qL3_93_91.getD 3 0) = qL3_93_91.getD 2 0 := by decide +kernel

theorem stL3_93_91_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 3 []) (qL3_93_91.getD 4 0) = qL3_93_91.getD 3 0 := by decide +kernel

theorem stL3_93_91_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 4 []) (qL3_93_91.getD 5 0) = qL3_93_91.getD 4 0 := by decide +kernel

theorem stL3_93_91_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 5 []) (qL3_93_91.getD 6 0) = qL3_93_91.getD 5 0 := by decide +kernel

theorem stL3_93_91_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 6 []) (qL3_93_91.getD 7 0) = qL3_93_91.getD 6 0 := by decide +kernel

theorem stL3_93_91_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 7 []) (qL3_93_91.getD 8 0) = qL3_93_91.getD 7 0 := by decide +kernel

theorem stL3_93_91_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 8 []) (qL3_93_91.getD 9 0) = qL3_93_91.getD 8 0 := by decide +kernel

theorem stL3_93_91_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_93_91.getD 9 []) (qL3_93_91.getD 10 0) = qL3_93_91.getD 9 0 := by decide +kernel

theorem stR3_93_91_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_93_91.getD 0 []) (qR3_93_91.getD 1 0) = qR3_93_91.getD 0 0 := by decide +kernel

theorem stR3_93_91_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_93_91.getD 1 []) (qR3_93_91.getD 2 0) = qR3_93_91.getD 1 0 := by decide +kernel

theorem stR3_93_91_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_93_91.getD 2 []) (qR3_93_91.getD 3 0) = qR3_93_91.getD 2 0 := by decide +kernel

theorem evL3_93_91 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_93_91 ++ LWL_93_91) 221549 = qL3_93_91.getD 0 0 := by
  have hlen : csL_93_91.length = 10 := by decide +kernel
  have hfl : csL_93_91.flatten = XZ_93_91 ++ LWL_93_91 := by decide +kernel
  have hq : qL3_93_91.getD 10 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_93_91 (fun k => qL3_93_91.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_93_91_0, stL3_93_91_1, stL3_93_91_2, stL3_93_91_3, stL3_93_91_4, stL3_93_91_5, stL3_93_91_6, stL3_93_91_7, stL3_93_91_8, stL3_93_91_9])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_93_91 : apF (letN CFSG.KD.Fi24Net.NW) (G_93_91 ++ XZ_93_91) 221549 = qR3_93_91.getD 0 0 := by
  have hlen : csR_93_91.length = 3 := by decide +kernel
  have hfl : csR_93_91.flatten = G_93_91 ++ XZ_93_91 := by decide +kernel
  have hq : qR3_93_91.getD 3 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_93_91 (fun k => qR3_93_91.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_93_91_0, stR3_93_91_1, stR3_93_91_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_93_91 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_93_91 ++ LWL_93_91) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_93_91 ++ XZ_93_91) 221549 := by
  rw [evL3_93_91, evR3_93_91]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
