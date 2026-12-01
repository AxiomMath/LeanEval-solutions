module

public import LeanEval.Ore.Lie.Tits.CertHDef
public import LeanEval.Ore.Lie.Tits.CertH0
public import LeanEval.Ore.Lie.Tits.CertH1
public import CFSG.Sporadic.Schreier.TitsInv
public import Certificates.Kernel.Sporadic.Tits.LocS
public import Certificates.Kernel.Sporadic.Tits.LocN
public import Certificates.Kernel.Sporadic.Tits.LocH
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: certificate chain `H`, final check

Collects the chunks `Tits.CertH0`, `CertH1` and checks the leaf counts and the overall
commutator property (`allH`, `leaves_H`) for chain `H` by kernel computation.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits.CertH

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.SporSch
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.Tits2264 CertificateChecks.KernelSpor.Tits2268
open CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.Tits.Kern CFSG.LeanEval.Ore.Tits.Data
open CFSG.Sporadic.Schreier.Tits CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native

theorem e0 : rcnt (TitsH.LR 0) = 10 := Nat.eq_of_beq_eq_true (by quickRfl)
theorem e1 : rcnt (TitsH.LR 1) = 8 := Nat.eq_of_beq_eq_true (by quickRfl)

theorem allH : all5K 1755 (1755 * 11) TitsH.LR TitsH.TR QH = true := by
  refine all5K_of e0 e1 ?_
  intro a ha
  interval_cases a
  · exact CFSG.LeanEval.Ore.Tits.CertH.M0.row0
  · exact CFSG.LeanEval.Ore.Tits.CertH.M0.row1
  · exact CFSG.LeanEval.Ore.Tits.CertH.M0.row2
  · exact CFSG.LeanEval.Ore.Tits.CertH.M0.row3
  · exact CFSG.LeanEval.Ore.Tits.CertH.M0.row4
  · exact CFSG.LeanEval.Ore.Tits.CertH.M1.row5
  · exact CFSG.LeanEval.Ore.Tits.CertH.M1.row6
  · exact CFSG.LeanEval.Ore.Tits.CertH.M1.row7
  · exact CFSG.LeanEval.Ore.Tits.CertH.M1.row8
  · exact CFSG.LeanEval.Ore.Tits.CertH.M1.row9

open Classical in
theorem leaves_H (τ : Equiv.Perm (Fin 1755)) (hτ : Rep 1755 (unpack 1755 11 TitsF) τ) :
    all5 1755 titsHLevels (predP (fun σ => σ * τ = τ * σ →
      ∃ x ∈ titsD, ∃ y ∈ titsD, σ = x * y * x⁻¹ * y⁻¹)) = true :=
  leaves_all5 _ bindsH permH TitsH.hl
    (fun k t0 t1 t2 t3 t4 c0 c1 c2 c3 c4 hq σ hσ hc =>
      QWc_sound tabH TitsF k t0 t1 t2 t3 t4 CertificateChecks.KernelSporSch.TitsFive.cF c0 c1 c2 c3 c4 hq σ τ hσ hτ hc)
    allH

end CFSG.LeanEval.Ore.Tits.CertH
