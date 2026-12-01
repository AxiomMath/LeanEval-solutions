module

public import Certificates.Kernel.KDense.Basic
public import Certificates.Kernel.KDense.DataOk
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.EntG0
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.EntG1
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.EntG2
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.EntG3
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.EntG4
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.EntG5
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.EntG6
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.EntG7
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.EntG8

/-!
# G27: `dataOK` for the extended table

Kernel-checked proof `data_ok2` that the extended table `KDTG.T2` (178 entries, from `EntG0`–`EntG8`) passes `dataOK`, combining it with the base facts (`th_ok`, `oct_ok`, `du1_ok`, `keys_ok`, `keyPlanes_ok`, `fix_ok`).
-/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG

open CFSG.KC CFSG.KC.KDense CertificateChecks.KernelKDense

set_option maxRecDepth 100000

theorem arrs_length2 : CFSG.KD.KDTG.T2.arrs.length = 178 := rfl

theorem tab_ok2 : tabOK CFSG.KD.KDF.F CFSG.KD.KDTG.T2 = true :=
  tabOK_of_entries _ _ (by rw [arrs_length2]; kd_all CFSG.KD.KDTGE 178)

theorem data_ok2 : dataOK CFSG.KD.KDF.F CFSG.KD.KDTG.T2 CFSG.KD.KDF.KT CFSG.KD.KDF.TH CFSG.KD.KDF.OCT
    CFSG.KD.KDF.DU1 = true :=
  CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.th_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.oct_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.du1_ok
    (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.keys_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.keyPlanes_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.fix_ok
      tab_ok2)))))

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG

end
