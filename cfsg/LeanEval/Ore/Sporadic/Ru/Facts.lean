module

public import LeanEval.Ore.Sporadic.Ru.Gens
public import LeanEval.Ore.Sporadic.Ru.Data
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp

/-!
# Ru on 4060 points (corpus `ruP`): the generator facts of the certificate data
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.RuS

open Equiv CFSG.Sporadic.RuSchreier CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitFast
  CertificateChecks.KernelSporSch


open CFSG.LeanEval.Ore.CertKitFast.Ru in
theorem CA_eq : data.CA = RuG.A0 := by decide +kernel
open CFSG.LeanEval.Ore.CertKitFast.Ru in
theorem CB_eq : data.CB = RuG.A1 := by decide +kernel
open CFSG.LeanEval.Ore.CertKitFast.Ru in
theorem chkA_true : chkInv RuG.A0 data.CAi = true := by decide +kernel
open CFSG.LeanEval.Ore.CertKitFast.Ru in
theorem chkB_true : chkInv RuG.A1 data.CBi = true := by decide +kernel

open CFSG.LeanEval.Ore.CertKitFast.Ru in
theorem ruGen : GenFacts data ruP ruA0 ruA1 where
  hmn := by decide
  closure := rfl
  hA := by rw [CA_eq]; exact prep_A0
  hAi := prep_inv _ _ _ prep_A0 chkA_true
  hB := by rw [CB_eq]; exact prep_A1
  hBi := prep_inv _ _ _ prep_A1 chkB_true

end CFSG.LeanEval.Ore.RuS
