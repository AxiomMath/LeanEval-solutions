module

public import Certificates.Kernel.KDense.Basic
public import Certificates.Kernel.KDense.DataOk
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY0
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY1
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY2
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY3
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY4
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY5
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY6
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY7
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY8
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY9
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY10
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY11
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY12
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY13
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY14
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY15
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY16
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY17
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY18
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY19
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY20
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY21
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY22
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY23
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY24
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY25
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY26
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY27
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY28
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY29
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY30
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY31
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY32
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY33
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY34
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY35
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY36
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY37
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY38
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY39
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY40
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY41
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY42
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY43
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY44
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY45
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY46
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY47
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY48
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY49
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY50
public import LeanEval.Ore.Sporadic.MWord.TabY.EntY51

public section

namespace CFSG.LeanEval.Ore.MWord.TabY

open CFSG.KC CFSG.KC.KDense CertificateChecks.KernelKDense

set_option maxRecDepth 100000

theorem arrs_length2 : CFSG.KD.KDTY.T2.arrs.length = 207 := rfl

theorem tab_ok2 : tabOK CFSG.KD.KDF.F CFSG.KD.KDTY.T2 = true :=
  tabOK_of_entries _ _ (by rw [arrs_length2]; kd_all CFSG.KD.KDTYE 207)

theorem data_ok2 : dataOK CFSG.KD.KDF.F CFSG.KD.KDTY.T2 CFSG.KD.KDF.KT CFSG.KD.KDF.TH CFSG.KD.KDF.OCT
    CFSG.KD.KDF.DU1 = true :=
  CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.th_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.oct_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.du1_ok
    (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.keys_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.keyPlanes_ok (CertificateChecks.KernelKDense.andB_true CFSG.KD.KDF.fix_ok
      tab_ok2)))))

end CFSG.LeanEval.Ore.MWord.TabY

end
