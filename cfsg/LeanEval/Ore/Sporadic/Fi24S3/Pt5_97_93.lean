module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_97_93
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_97_93_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 0 []) (qL5_97_93.getD 1 0) = qL5_97_93.getD 0 0 := by decide +kernel

theorem stL5_97_93_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 1 []) (qL5_97_93.getD 2 0) = qL5_97_93.getD 1 0 := by decide +kernel

theorem stL5_97_93_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 2 []) (qL5_97_93.getD 3 0) = qL5_97_93.getD 2 0 := by decide +kernel

theorem stL5_97_93_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 3 []) (qL5_97_93.getD 4 0) = qL5_97_93.getD 3 0 := by decide +kernel

theorem stL5_97_93_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 4 []) (qL5_97_93.getD 5 0) = qL5_97_93.getD 4 0 := by decide +kernel

theorem stL5_97_93_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 5 []) (qL5_97_93.getD 6 0) = qL5_97_93.getD 5 0 := by decide +kernel

theorem stL5_97_93_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 6 []) (qL5_97_93.getD 7 0) = qL5_97_93.getD 6 0 := by decide +kernel

theorem stL5_97_93_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 7 []) (qL5_97_93.getD 8 0) = qL5_97_93.getD 7 0 := by decide +kernel

theorem stL5_97_93_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 8 []) (qL5_97_93.getD 9 0) = qL5_97_93.getD 8 0 := by decide +kernel

theorem stL5_97_93_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_97_93.getD 9 []) (qL5_97_93.getD 10 0) = qL5_97_93.getD 9 0 := by decide +kernel

theorem stR5_97_93_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_97_93.getD 0 []) (qR5_97_93.getD 1 0) = qR5_97_93.getD 0 0 := by decide +kernel

theorem stR5_97_93_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_97_93.getD 1 []) (qR5_97_93.getD 2 0) = qR5_97_93.getD 1 0 := by decide +kernel

theorem stR5_97_93_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_97_93.getD 2 []) (qR5_97_93.getD 3 0) = qR5_97_93.getD 2 0 := by decide +kernel

theorem evL5_97_93 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_97_93 ++ LWL_97_93) 186844 = qL5_97_93.getD 0 0 := by
  have hlen : csL_97_93.length = 10 := by decide +kernel
  have hfl : csL_97_93.flatten = XZ_97_93 ++ LWL_97_93 := by decide +kernel
  have hq : qL5_97_93.getD 10 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_97_93 (fun k => qL5_97_93.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_97_93_0, stL5_97_93_1, stL5_97_93_2, stL5_97_93_3, stL5_97_93_4, stL5_97_93_5, stL5_97_93_6, stL5_97_93_7, stL5_97_93_8, stL5_97_93_9])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_97_93 : apF (letN CFSG.KD.Fi24Net.NW) (G_97_93 ++ XZ_97_93) 186844 = qR5_97_93.getD 0 0 := by
  have hlen : csR_97_93.length = 3 := by decide +kernel
  have hfl : csR_97_93.flatten = G_97_93 ++ XZ_97_93 := by decide +kernel
  have hq : qR5_97_93.getD 3 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_97_93 (fun k => qR5_97_93.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_97_93_0, stR5_97_93_1, stR5_97_93_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_97_93 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_97_93 ++ LWL_97_93) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_97_93 ++ XZ_97_93) 186844 := by
  rw [evL5_97_93, evR5_97_93]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
