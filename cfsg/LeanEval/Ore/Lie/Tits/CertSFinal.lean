module

public import LeanEval.Ore.Lie.Tits.CertSDef
public import LeanEval.Ore.Lie.Tits.CertS0
public import LeanEval.Ore.Lie.Tits.CertS1
public import LeanEval.Ore.Lie.Tits.CertS2
public import LeanEval.Ore.Lie.Tits.CertS3
public import LeanEval.Ore.Lie.Tits.CertS4
public import LeanEval.Ore.Lie.Tits.CertS5
public import LeanEval.Ore.Lie.Tits.CertS6
public import LeanEval.Ore.Lie.Tits.CertS7
public import CFSG.Sporadic.Schreier.TitsInv
public import Certificates.Kernel.Sporadic.Tits.LocS
public import Certificates.Kernel.Sporadic.Tits.LocN
public import Certificates.Kernel.Sporadic.Tits.LocH
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: certificate chain `S`, final check

Collects the eight generated chunks `Tits.CertS0`–`CertS7` and checks the leaf counts and
the overall commutator property for chain `S` by kernel computation.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits.CertS

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.SporSch
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.Tits2264 CertificateChecks.KernelSpor.Tits2268
open CFSG.LeanEval.Ore.Tits.Kern CFSG.LeanEval.Ore.Tits.Data
open CFSG.Sporadic.Schreier.Tits CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native

theorem e0 : rcnt (TitsS.LR 0) = 8 := Nat.eq_of_beq_eq_true (by quickRfl)
theorem e1 : rcnt (TitsS.LR 1) = 2 := Nat.eq_of_beq_eq_true (by quickRfl)

theorem allS : all5K 1755 (1755 * 11) TitsS.LR TitsS.TR QS = true := by
  refine all5K_of e0 e1 ?_
  intro a ha
  interval_cases a
  · exact CFSG.LeanEval.Ore.Tits.CertS.M0.row0
  · exact CFSG.LeanEval.Ore.Tits.CertS.M1.row1
  · exact CFSG.LeanEval.Ore.Tits.CertS.M2.row2
  · exact CFSG.LeanEval.Ore.Tits.CertS.M3.row3
  · exact CFSG.LeanEval.Ore.Tits.CertS.M4.row4
  · exact CFSG.LeanEval.Ore.Tits.CertS.M5.row5
  · exact CFSG.LeanEval.Ore.Tits.CertS.M6.row6
  · exact CFSG.LeanEval.Ore.Tits.CertS.M7.row7

open Classical in
theorem leaves_S :
    all5 1755 titsSLevels (predP (fun σ => ∃ x ∈ titsD, ∃ y ∈ titsD, σ = x * y * x⁻¹ * y⁻¹)) = true :=
  leaves_all5 _ bindsS permS TitsS.hl
    (fun k t0 t1 t2 t3 t4 c0 c1 c2 c3 c4 hq σ hσ => QW_sound tabS k t0 t1 t2 t3 t4 c0 c1 c2 c3 c4 hq σ hσ)
    allS

end CFSG.LeanEval.Ore.Tits.CertS
