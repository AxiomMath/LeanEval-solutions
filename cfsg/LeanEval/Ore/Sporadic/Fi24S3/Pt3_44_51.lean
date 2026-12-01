module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_44_51
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_44_51_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 0 []) (qL3_44_51.getD 1 0) = qL3_44_51.getD 0 0 := by decide +kernel

theorem stL3_44_51_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 1 []) (qL3_44_51.getD 2 0) = qL3_44_51.getD 1 0 := by decide +kernel

theorem stL3_44_51_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 2 []) (qL3_44_51.getD 3 0) = qL3_44_51.getD 2 0 := by decide +kernel

theorem stL3_44_51_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 3 []) (qL3_44_51.getD 4 0) = qL3_44_51.getD 3 0 := by decide +kernel

theorem stR3_44_51_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_51.getD 0 []) (qR3_44_51.getD 1 0) = qR3_44_51.getD 0 0 := by decide +kernel

theorem stR3_44_51_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_51.getD 1 []) (qR3_44_51.getD 2 0) = qR3_44_51.getD 1 0 := by decide +kernel

theorem evL3_44_51 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_51 ++ LWL_44_51) 221549 = qL3_44_51.getD 0 0 := by
  have hlen : csL_44_51.length = 4 := by decide +kernel
  have hfl : csL_44_51.flatten = XZ_44_51 ++ LWL_44_51 := by decide +kernel
  have hq : qL3_44_51.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_44_51 (fun k => qL3_44_51.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_44_51_0, stL3_44_51_1, stL3_44_51_2, stL3_44_51_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_44_51 : apF (letN CFSG.KD.Fi24Net.NW) (G_44_51 ++ XZ_44_51) 221549 = qR3_44_51.getD 0 0 := by
  have hlen : csR_44_51.length = 2 := by decide +kernel
  have hfl : csR_44_51.flatten = G_44_51 ++ XZ_44_51 := by decide +kernel
  have hq : qR3_44_51.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_44_51 (fun k => qR3_44_51.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_44_51_0, stR3_44_51_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_44_51 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_51 ++ LWL_44_51) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_44_51 ++ XZ_44_51) 221549 := by
  rw [evL3_44_51, evR3_44_51]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
