module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_16_20
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 0 []) (qL1_16_20.getD 1 0) = qL1_16_20.getD 0 0 := by decide +kernel

theorem stL1_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 1 []) (qL1_16_20.getD 2 0) = qL1_16_20.getD 1 0 := by decide +kernel

theorem stL1_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 2 []) (qL1_16_20.getD 3 0) = qL1_16_20.getD 2 0 := by decide +kernel

theorem stL1_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 3 []) (qL1_16_20.getD 4 0) = qL1_16_20.getD 3 0 := by decide +kernel

theorem stL1_16_20_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 4 []) (qL1_16_20.getD 5 0) = qL1_16_20.getD 4 0 := by decide +kernel

theorem stL1_16_20_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 5 []) (qL1_16_20.getD 6 0) = qL1_16_20.getD 5 0 := by decide +kernel

theorem stL1_16_20_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 6 []) (qL1_16_20.getD 7 0) = qL1_16_20.getD 6 0 := by decide +kernel

theorem stL1_16_20_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 7 []) (qL1_16_20.getD 8 0) = qL1_16_20.getD 7 0 := by decide +kernel

theorem stL1_16_20_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 8 []) (qL1_16_20.getD 9 0) = qL1_16_20.getD 8 0 := by decide +kernel

theorem stR1_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 0 []) (qR1_16_20.getD 1 0) = qR1_16_20.getD 0 0 := by decide +kernel

theorem stR1_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 1 []) (qR1_16_20.getD 2 0) = qR1_16_20.getD 1 0 := by decide +kernel

theorem stR1_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 2 []) (qR1_16_20.getD 3 0) = qR1_16_20.getD 2 0 := by decide +kernel

theorem stR1_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 3 []) (qR1_16_20.getD 4 0) = qR1_16_20.getD 3 0 := by decide +kernel

theorem evL1_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 305530 = qL1_16_20.getD 0 0 := by
  have hlen : csL_16_20.length = 9 := by decide +kernel
  have hfl : csL_16_20.flatten = XZ_16_20 ++ LWL_16_20 := by decide +kernel
  have hq : qL1_16_20.getD 9 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_16_20 (fun k => qL1_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_16_20_0, stL1_16_20_1, stL1_16_20_2, stL1_16_20_3, stL1_16_20_4, stL1_16_20_5, stL1_16_20_6, stL1_16_20_7, stL1_16_20_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 305530 = qR1_16_20.getD 0 0 := by
  have hlen : csR_16_20.length = 4 := by decide +kernel
  have hfl : csR_16_20.flatten = G_16_20 ++ XZ_16_20 := by decide +kernel
  have hq : qR1_16_20.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_16_20 (fun k => qR1_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_16_20_0, stR1_16_20_1, stR1_16_20_2, stR1_16_20_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 305530 := by
  rw [evL1_16_20, evR1_16_20]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
