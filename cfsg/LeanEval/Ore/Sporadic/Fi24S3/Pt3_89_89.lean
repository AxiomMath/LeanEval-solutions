module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_89_89
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_89_89_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_89.getD 0 []) (qL3_89_89.getD 1 0) = qL3_89_89.getD 0 0 := by decide +kernel

theorem stL3_89_89_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_89.getD 1 []) (qL3_89_89.getD 2 0) = qL3_89_89.getD 1 0 := by decide +kernel

theorem stL3_89_89_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_89.getD 2 []) (qL3_89_89.getD 3 0) = qL3_89_89.getD 2 0 := by decide +kernel

theorem stL3_89_89_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_89.getD 3 []) (qL3_89_89.getD 4 0) = qL3_89_89.getD 3 0 := by decide +kernel

theorem stL3_89_89_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_89.getD 4 []) (qL3_89_89.getD 5 0) = qL3_89_89.getD 4 0 := by decide +kernel

theorem stL3_89_89_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_89.getD 5 []) (qL3_89_89.getD 6 0) = qL3_89_89.getD 5 0 := by decide +kernel

theorem stL3_89_89_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_89.getD 6 []) (qL3_89_89.getD 7 0) = qL3_89_89.getD 6 0 := by decide +kernel

theorem stL3_89_89_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_89.getD 7 []) (qL3_89_89.getD 8 0) = qL3_89_89.getD 7 0 := by decide +kernel

theorem stL3_89_89_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_89.getD 8 []) (qL3_89_89.getD 9 0) = qL3_89_89.getD 8 0 := by decide +kernel

theorem stR3_89_89_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_89_89.getD 0 []) (qR3_89_89.getD 1 0) = qR3_89_89.getD 0 0 := by decide +kernel

theorem stR3_89_89_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_89_89.getD 1 []) (qR3_89_89.getD 2 0) = qR3_89_89.getD 1 0 := by decide +kernel

theorem evL3_89_89 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_89_89 ++ LWL_89_89) 221549 = qL3_89_89.getD 0 0 := by
  have hlen : csL_89_89.length = 9 := by decide +kernel
  have hfl : csL_89_89.flatten = XZ_89_89 ++ LWL_89_89 := by decide +kernel
  have hq : qL3_89_89.getD 9 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_89_89 (fun k => qL3_89_89.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_89_89_0, stL3_89_89_1, stL3_89_89_2, stL3_89_89_3, stL3_89_89_4, stL3_89_89_5, stL3_89_89_6, stL3_89_89_7, stL3_89_89_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_89_89 : apF (letN CFSG.KD.Fi24Net.NW) (G_89_89 ++ XZ_89_89) 221549 = qR3_89_89.getD 0 0 := by
  have hlen : csR_89_89.length = 2 := by decide +kernel
  have hfl : csR_89_89.flatten = G_89_89 ++ XZ_89_89 := by decide +kernel
  have hq : qR3_89_89.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_89_89 (fun k => qR3_89_89.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_89_89_0, stR3_89_89_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_89_89 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_89_89 ++ LWL_89_89) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_89_89 ++ XZ_89_89) 221549 := by
  rw [evL3_89_89, evR3_89_89]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
