module

public import Certificates.Kernel.KDense.Basic
public import Certificates.Kernel.KDense.DataOk
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH0
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH1
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH2
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH3
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH4
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH5
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH6
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH7
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH8
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH9
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH10
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH11
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH12
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH13
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH14
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH15
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH16
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH17
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH18
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH19
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH20
public import LeanEval.Ore.Sporadic.MWord.TabH.EntH21

public section

namespace CFSG.LeanEval.Ore.MWord.TabH

open CFSG.KC CFSG.KC.KDense CertificateChecks.KernelKDense

set_option maxRecDepth 100000

theorem arrs_length2 : CFSG.KD.KDTH.T2.arrs.length = 85 := rfl

theorem tab_ok2 : tabOK CFSG.KD.KDF.F CFSG.KD.KDTH.T2 = true :=
  tabOK_of_entries _ _ (by rw [arrs_length2]; kd_all CFSG.KD.KDTHE 85)

theorem data_ok2 : dataOK CFSG.KD.KDF.F CFSG.KD.KDTH.T2 CFSG.KD.KDF.KT CFSG.KD.KDF.TH CFSG.KD.KDF.OCT
    CFSG.KD.KDF.DU1 = true :=
  CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.th_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.oct_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.du1_ok
    (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.keys_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.keyPlanes_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.fix_ok
      tab_ok2)))))

end CFSG.LeanEval.Ore.MWord.TabH

end
