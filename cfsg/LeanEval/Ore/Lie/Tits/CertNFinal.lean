module

public import LeanEval.Ore.Lie.Tits.CertNDef
public import LeanEval.Ore.Lie.Tits.CertN0
public import LeanEval.Ore.Lie.Tits.CertN1
public import LeanEval.Ore.Lie.Tits.CertN2
public import LeanEval.Ore.Lie.Tits.CertN3
public import LeanEval.Ore.Lie.Tits.CertN4
public import LeanEval.Ore.Lie.Tits.CertN5
public import LeanEval.Ore.Lie.Tits.CertN6
public import LeanEval.Ore.Lie.Tits.CertN7
public import CFSG.Sporadic.Schreier.TitsInv
public import Certificates.Kernel.Sporadic.Tits.LocS
public import Certificates.Kernel.Sporadic.Tits.LocN
public import Certificates.Kernel.Sporadic.Tits.LocH
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: certificate chain `N`, final check

Collects the eight generated chunks `Tits.CertN0`–`CertN7` and checks the leaf counts and
the overall commutator property for chain `N` by kernel computation.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits.CertN

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.SporSch
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.Tits2264 CertificateChecks.KernelSpor.Tits2268
open CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.Tits.Kern CFSG.LeanEval.Ore.Tits.Data
open CFSG.Sporadic.Schreier.Tits CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native

theorem e0 : rcnt (TitsN.LR 0) = 24 := Nat.eq_of_beq_eq_true (by quickRfl)
theorem e1 : rcnt (TitsN.LR 1) = 2 := Nat.eq_of_beq_eq_true (by quickRfl)

theorem allN : all5K 1755 (1755 * 11) TitsN.LR TitsN.TR QN = true := by
  refine all5K_of e0 e1 ?_
  intro a ha
  interval_cases a
  · exact CFSG.LeanEval.Ore.Tits.CertN.M0.row0
  · exact CFSG.LeanEval.Ore.Tits.CertN.M0.row1
  · exact CFSG.LeanEval.Ore.Tits.CertN.M0.row2
  · exact CFSG.LeanEval.Ore.Tits.CertN.M1.row3
  · exact CFSG.LeanEval.Ore.Tits.CertN.M1.row4
  · exact CFSG.LeanEval.Ore.Tits.CertN.M1.row5
  · exact CFSG.LeanEval.Ore.Tits.CertN.M2.row6
  · exact CFSG.LeanEval.Ore.Tits.CertN.M2.row7
  · exact CFSG.LeanEval.Ore.Tits.CertN.M2.row8
  · exact CFSG.LeanEval.Ore.Tits.CertN.M3.row9
  · exact CFSG.LeanEval.Ore.Tits.CertN.M3.row10
  · exact CFSG.LeanEval.Ore.Tits.CertN.M3.row11
  · exact CFSG.LeanEval.Ore.Tits.CertN.M4.row12
  · exact CFSG.LeanEval.Ore.Tits.CertN.M4.row13
  · exact CFSG.LeanEval.Ore.Tits.CertN.M4.row14
  · exact CFSG.LeanEval.Ore.Tits.CertN.M5.row15
  · exact CFSG.LeanEval.Ore.Tits.CertN.M5.row16
  · exact CFSG.LeanEval.Ore.Tits.CertN.M5.row17
  · exact CFSG.LeanEval.Ore.Tits.CertN.M6.row18
  · exact CFSG.LeanEval.Ore.Tits.CertN.M6.row19
  · exact CFSG.LeanEval.Ore.Tits.CertN.M6.row20
  · exact CFSG.LeanEval.Ore.Tits.CertN.M7.row21
  · exact CFSG.LeanEval.Ore.Tits.CertN.M7.row22
  · exact CFSG.LeanEval.Ore.Tits.CertN.M7.row23

open Classical in
theorem leaves_N (τ : Equiv.Perm (Fin 1755)) (hτ : Rep 1755 (unpack 1755 11 TitsT) τ) :
    all5 1755 titsNLevels (predP (fun σ => σ * τ = τ * σ →
      ∃ x ∈ titsD, ∃ y ∈ titsD, σ = x * y * x⁻¹ * y⁻¹)) = true :=
  leaves_all5 _ bindsN permN TitsN.hl
    (fun k t0 t1 t2 t3 t4 c0 c1 c2 c3 c4 hq σ hσ hc =>
      QWc_sound tabN TitsT k t0 t1 t2 t3 t4 CertificateChecks.KernelSporSch.TitsInv.cT c0 c1 c2 c3 c4 hq σ τ hσ hτ hc)
    allN

end CFSG.LeanEval.Ore.Tits.CertN
