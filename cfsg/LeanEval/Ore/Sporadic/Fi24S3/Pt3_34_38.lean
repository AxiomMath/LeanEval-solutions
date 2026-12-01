module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_34_38
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_34_38_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_34_38.getD 0 []) (qL3_34_38.getD 1 0) = qL3_34_38.getD 0 0 := by decide +kernel

theorem stL3_34_38_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_34_38.getD 1 []) (qL3_34_38.getD 2 0) = qL3_34_38.getD 1 0 := by decide +kernel

theorem stL3_34_38_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_34_38.getD 2 []) (qL3_34_38.getD 3 0) = qL3_34_38.getD 2 0 := by decide +kernel

theorem stL3_34_38_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_34_38.getD 3 []) (qL3_34_38.getD 4 0) = qL3_34_38.getD 3 0 := by decide +kernel

theorem stL3_34_38_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_34_38.getD 4 []) (qL3_34_38.getD 5 0) = qL3_34_38.getD 4 0 := by decide +kernel

theorem stL3_34_38_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_34_38.getD 5 []) (qL3_34_38.getD 6 0) = qL3_34_38.getD 5 0 := by decide +kernel

theorem stL3_34_38_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_34_38.getD 6 []) (qL3_34_38.getD 7 0) = qL3_34_38.getD 6 0 := by decide +kernel

theorem stR3_34_38_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_34_38.getD 0 []) (qR3_34_38.getD 1 0) = qR3_34_38.getD 0 0 := by decide +kernel

theorem stR3_34_38_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_34_38.getD 1 []) (qR3_34_38.getD 2 0) = qR3_34_38.getD 1 0 := by decide +kernel

theorem evL3_34_38 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_34_38 ++ LWL_34_38) 221549 = qL3_34_38.getD 0 0 := by
  have hlen : csL_34_38.length = 7 := by decide +kernel
  have hfl : csL_34_38.flatten = XZ_34_38 ++ LWL_34_38 := by decide +kernel
  have hq : qL3_34_38.getD 7 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_34_38 (fun k => qL3_34_38.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_34_38_0, stL3_34_38_1, stL3_34_38_2, stL3_34_38_3, stL3_34_38_4, stL3_34_38_5, stL3_34_38_6])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_34_38 : apF (letN CFSG.KD.Fi24Net.NW) (G_34_38 ++ XZ_34_38) 221549 = qR3_34_38.getD 0 0 := by
  have hlen : csR_34_38.length = 2 := by decide +kernel
  have hfl : csR_34_38.flatten = G_34_38 ++ XZ_34_38 := by decide +kernel
  have hq : qR3_34_38.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_34_38 (fun k => qR3_34_38.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_34_38_0, stR3_34_38_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_34_38 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_34_38 ++ LWL_34_38) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_34_38 ++ XZ_34_38) 221549 := by
  rw [evL3_34_38, evR3_34_38]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
