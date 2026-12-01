module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_44_51
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_44_51_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 0 []) (qL4_44_51.getD 1 0) = qL4_44_51.getD 0 0 := by decide +kernel

theorem stL4_44_51_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 1 []) (qL4_44_51.getD 2 0) = qL4_44_51.getD 1 0 := by decide +kernel

theorem stL4_44_51_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 2 []) (qL4_44_51.getD 3 0) = qL4_44_51.getD 2 0 := by decide +kernel

theorem stL4_44_51_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 3 []) (qL4_44_51.getD 4 0) = qL4_44_51.getD 3 0 := by decide +kernel

theorem stR4_44_51_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_51.getD 0 []) (qR4_44_51.getD 1 0) = qR4_44_51.getD 0 0 := by decide +kernel

theorem stR4_44_51_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_51.getD 1 []) (qR4_44_51.getD 2 0) = qR4_44_51.getD 1 0 := by decide +kernel

theorem evL4_44_51 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_51 ++ LWL_44_51) 266275 = qL4_44_51.getD 0 0 := by
  have hlen : csL_44_51.length = 4 := by decide +kernel
  have hfl : csL_44_51.flatten = XZ_44_51 ++ LWL_44_51 := by decide +kernel
  have hq : qL4_44_51.getD 4 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_44_51 (fun k => qL4_44_51.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_44_51_0, stL4_44_51_1, stL4_44_51_2, stL4_44_51_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_44_51 : apF (letN CFSG.KD.Fi24Net.NW) (G_44_51 ++ XZ_44_51) 266275 = qR4_44_51.getD 0 0 := by
  have hlen : csR_44_51.length = 2 := by decide +kernel
  have hfl : csR_44_51.flatten = G_44_51 ++ XZ_44_51 := by decide +kernel
  have hq : qR4_44_51.getD 2 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_44_51 (fun k => qR4_44_51.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_44_51_0, stR4_44_51_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_44_51 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_51 ++ LWL_44_51) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_44_51 ++ XZ_44_51) 266275 := by
  rw [evL4_44_51, evR4_44_51]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
