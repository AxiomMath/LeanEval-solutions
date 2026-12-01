module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_51_58
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_51_58_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_58.getD 0 []) (qL5_51_58.getD 1 0) = qL5_51_58.getD 0 0 := by decide +kernel

theorem stL5_51_58_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_58.getD 1 []) (qL5_51_58.getD 2 0) = qL5_51_58.getD 1 0 := by decide +kernel

theorem stL5_51_58_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_58.getD 2 []) (qL5_51_58.getD 3 0) = qL5_51_58.getD 2 0 := by decide +kernel

theorem stL5_51_58_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_58.getD 3 []) (qL5_51_58.getD 4 0) = qL5_51_58.getD 3 0 := by decide +kernel

theorem stL5_51_58_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_58.getD 4 []) (qL5_51_58.getD 5 0) = qL5_51_58.getD 4 0 := by decide +kernel

theorem stR5_51_58_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_58.getD 0 []) (qR5_51_58.getD 1 0) = qR5_51_58.getD 0 0 := by decide +kernel

theorem stR5_51_58_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_58.getD 1 []) (qR5_51_58.getD 2 0) = qR5_51_58.getD 1 0 := by decide +kernel

theorem evL5_51_58 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_51_58 ++ LWL_51_58) 186844 = qL5_51_58.getD 0 0 := by
  have hlen : csL_51_58.length = 5 := by decide +kernel
  have hfl : csL_51_58.flatten = XZ_51_58 ++ LWL_51_58 := by decide +kernel
  have hq : qL5_51_58.getD 5 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_51_58 (fun k => qL5_51_58.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_51_58_0, stL5_51_58_1, stL5_51_58_2, stL5_51_58_3, stL5_51_58_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_51_58 : apF (letN CFSG.KD.Fi24Net.NW) (G_51_58 ++ XZ_51_58) 186844 = qR5_51_58.getD 0 0 := by
  have hlen : csR_51_58.length = 2 := by decide +kernel
  have hfl : csR_51_58.flatten = G_51_58 ++ XZ_51_58 := by decide +kernel
  have hq : qR5_51_58.getD 2 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_51_58 (fun k => qR5_51_58.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_51_58_0, stR5_51_58_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_51_58 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_51_58 ++ LWL_51_58) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_51_58 ++ XZ_51_58) 186844 := by
  rw [evL5_51_58, evR5_51_58]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
