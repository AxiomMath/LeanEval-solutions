module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_89_88
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_89_88_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_88.getD 0 []) (qL1_89_88.getD 1 0) = qL1_89_88.getD 0 0 := by decide +kernel

theorem stL1_89_88_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_88.getD 1 []) (qL1_89_88.getD 2 0) = qL1_89_88.getD 1 0 := by decide +kernel

theorem stL1_89_88_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_88.getD 2 []) (qL1_89_88.getD 3 0) = qL1_89_88.getD 2 0 := by decide +kernel

theorem stL1_89_88_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_88.getD 3 []) (qL1_89_88.getD 4 0) = qL1_89_88.getD 3 0 := by decide +kernel

theorem stR1_89_88_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_89_88.getD 0 []) (qR1_89_88.getD 1 0) = qR1_89_88.getD 0 0 := by decide +kernel

theorem stR1_89_88_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_89_88.getD 1 []) (qR1_89_88.getD 2 0) = qR1_89_88.getD 1 0 := by decide +kernel

theorem evL1_89_88 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_89_88 ++ LWL_89_88) 305530 = qL1_89_88.getD 0 0 := by
  have hlen : csL_89_88.length = 4 := by decide +kernel
  have hfl : csL_89_88.flatten = XZ_89_88 ++ LWL_89_88 := by decide +kernel
  have hq : qL1_89_88.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_89_88 (fun k => qL1_89_88.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_89_88_0, stL1_89_88_1, stL1_89_88_2, stL1_89_88_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_89_88 : apF (letN CFSG.KD.Fi24Net.NW) (G_89_88 ++ XZ_89_88) 305530 = qR1_89_88.getD 0 0 := by
  have hlen : csR_89_88.length = 2 := by decide +kernel
  have hfl : csR_89_88.flatten = G_89_88 ++ XZ_89_88 := by decide +kernel
  have hq : qR1_89_88.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_89_88 (fun k => qR1_89_88.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_89_88_0, stR1_89_88_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_89_88 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_89_88 ++ LWL_89_88) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_89_88 ++ XZ_89_88) 305530 := by
  rw [evL1_89_88, evR1_89_88]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
