module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_66_73
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_66_73_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_73.getD 0 []) (qL1_66_73.getD 1 0) = qL1_66_73.getD 0 0 := by decide +kernel

theorem stL1_66_73_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_73.getD 1 []) (qL1_66_73.getD 2 0) = qL1_66_73.getD 1 0 := by decide +kernel

theorem stL1_66_73_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_73.getD 2 []) (qL1_66_73.getD 3 0) = qL1_66_73.getD 2 0 := by decide +kernel

theorem stL1_66_73_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_73.getD 3 []) (qL1_66_73.getD 4 0) = qL1_66_73.getD 3 0 := by decide +kernel

theorem stL1_66_73_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_73.getD 4 []) (qL1_66_73.getD 5 0) = qL1_66_73.getD 4 0 := by decide +kernel

theorem stL1_66_73_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_73.getD 5 []) (qL1_66_73.getD 6 0) = qL1_66_73.getD 5 0 := by decide +kernel

theorem stR1_66_73_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_66_73.getD 0 []) (qR1_66_73.getD 1 0) = qR1_66_73.getD 0 0 := by decide +kernel

theorem stR1_66_73_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_66_73.getD 1 []) (qR1_66_73.getD 2 0) = qR1_66_73.getD 1 0 := by decide +kernel

theorem evL1_66_73 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_66_73 ++ LWL_66_73) 305530 = qL1_66_73.getD 0 0 := by
  have hlen : csL_66_73.length = 6 := by decide +kernel
  have hfl : csL_66_73.flatten = XZ_66_73 ++ LWL_66_73 := by decide +kernel
  have hq : qL1_66_73.getD 6 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_66_73 (fun k => qL1_66_73.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_66_73_0, stL1_66_73_1, stL1_66_73_2, stL1_66_73_3, stL1_66_73_4, stL1_66_73_5])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_66_73 : apF (letN CFSG.KD.Fi24Net.NW) (G_66_73 ++ XZ_66_73) 305530 = qR1_66_73.getD 0 0 := by
  have hlen : csR_66_73.length = 2 := by decide +kernel
  have hfl : csR_66_73.flatten = G_66_73 ++ XZ_66_73 := by decide +kernel
  have hq : qR1_66_73.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_66_73 (fun k => qR1_66_73.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_66_73_0, stR1_66_73_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_66_73 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_66_73 ++ LWL_66_73) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_66_73 ++ XZ_66_73) 305530 := by
  rw [evL1_66_73, evR1_66_73]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
