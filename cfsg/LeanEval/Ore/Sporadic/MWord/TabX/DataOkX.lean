module

public import Certificates.Kernel.KDense.Basic
public import Certificates.Kernel.KDense.DataOk
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX0
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX1
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX2
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX3
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX4
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX5
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX6
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX7
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX8
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX9
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX10
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX11
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX12
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX13
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX14
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX15
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX16
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX17
public import LeanEval.Ore.Sporadic.MWord.TabX.EntX18

public section

namespace CFSG.LeanEval.Ore.MWord.TabX

open CFSG.KC CFSG.KC.KDense CertificateChecks.KernelKDense

set_option maxRecDepth 100000

theorem arrs_length2 : CFSG.KD.KDTX.T2.arrs.length = 74 := rfl

theorem tab_ok2 : tabOK CFSG.KD.KDF.F CFSG.KD.KDTX.T2 = true :=
  tabOK_of_entries _ _ (by rw [arrs_length2]; kd_all CFSG.KD.KDTXE 74)

theorem data_ok2 : dataOK CFSG.KD.KDF.F CFSG.KD.KDTX.T2 CFSG.KD.KDF.KT CFSG.KD.KDF.TH CFSG.KD.KDF.OCT
    CFSG.KD.KDF.DU1 = true :=
  CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.th_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.oct_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.du1_ok
    (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.keys_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.keyPlanes_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.fix_ok
      tab_ok2)))))

end CFSG.LeanEval.Ore.MWord.TabX

end
