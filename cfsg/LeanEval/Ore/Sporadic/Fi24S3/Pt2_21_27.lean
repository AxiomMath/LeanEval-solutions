module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_21_27
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL2_21_27_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_21_27.getD 0 []) (qL2_21_27.getD 1 0) = qL2_21_27.getD 0 0 := by decide +kernel

theorem stL2_21_27_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_21_27.getD 1 []) (qL2_21_27.getD 2 0) = qL2_21_27.getD 1 0 := by decide +kernel

theorem stL2_21_27_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_21_27.getD 2 []) (qL2_21_27.getD 3 0) = qL2_21_27.getD 2 0 := by decide +kernel

theorem stL2_21_27_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_21_27.getD 3 []) (qL2_21_27.getD 4 0) = qL2_21_27.getD 3 0 := by decide +kernel

theorem stL2_21_27_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_21_27.getD 4 []) (qL2_21_27.getD 5 0) = qL2_21_27.getD 4 0 := by decide +kernel

theorem stL2_21_27_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_21_27.getD 5 []) (qL2_21_27.getD 6 0) = qL2_21_27.getD 5 0 := by decide +kernel

theorem stL2_21_27_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_21_27.getD 6 []) (qL2_21_27.getD 7 0) = qL2_21_27.getD 6 0 := by decide +kernel

theorem stL2_21_27_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_21_27.getD 7 []) (qL2_21_27.getD 8 0) = qL2_21_27.getD 7 0 := by decide +kernel

theorem stL2_21_27_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_21_27.getD 8 []) (qL2_21_27.getD 9 0) = qL2_21_27.getD 8 0 := by decide +kernel

theorem stR2_21_27_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_21_27.getD 0 []) (qR2_21_27.getD 1 0) = qR2_21_27.getD 0 0 := by decide +kernel

theorem stR2_21_27_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_21_27.getD 1 []) (qR2_21_27.getD 2 0) = qR2_21_27.getD 1 0 := by decide +kernel

theorem evL2_21_27 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_21_27 ++ LWL_21_27) 5604 = qL2_21_27.getD 0 0 := by
  have hlen : csL_21_27.length = 9 := by decide +kernel
  have hfl : csL_21_27.flatten = XZ_21_27 ++ LWL_21_27 := by decide +kernel
  have hq : qL2_21_27.getD 9 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_21_27 (fun k => qL2_21_27.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_21_27_0, stL2_21_27_1, stL2_21_27_2, stL2_21_27_3, stL2_21_27_4, stL2_21_27_5, stL2_21_27_6, stL2_21_27_7, stL2_21_27_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_21_27 : apF (letN CFSG.KD.Fi24Net.NW) (G_21_27 ++ XZ_21_27) 5604 = qR2_21_27.getD 0 0 := by
  have hlen : csR_21_27.length = 2 := by decide +kernel
  have hfl : csR_21_27.flatten = G_21_27 ++ XZ_21_27 := by decide +kernel
  have hq : qR2_21_27.getD 2 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_21_27 (fun k => qR2_21_27.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_21_27_0, stR2_21_27_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_21_27 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_21_27 ++ LWL_21_27) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_21_27 ++ XZ_21_27) 5604 := by
  rw [evL2_21_27, evR2_21_27]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
