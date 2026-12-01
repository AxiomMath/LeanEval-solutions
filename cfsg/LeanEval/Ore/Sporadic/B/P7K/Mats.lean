module

public import CFSG.Certificates.Kernel.BabyMonster.StripLib
public import CFSG.Certificates.Kernel.BabyMonster.Native.F2n
public import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data0
public import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data1

/-!
# P7K: commutation of the basis matrix of `W` with the generator matrices, in the corpus strip format
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.KC.BM CFSG.KC.BM.SL

/-- `B_W * M = R * B_W` from a comparison of strip lists -/
theorem strip_comm (BW M R : List Nat) (hBW : BW.length = 69) (hR : R.length = 69)
    (hMw : wfMat M = true) (hBw : wfMat BW = true)
    (h : BW.map (mulSn 4370 M) = R.map (mulSn 4370 BW)) :
    stripMat BW * stripMat M = stripMat R * stripMat BW := by
  rw [wfMat_eq] at hMw hBw
  rw [stripMat_eq, stripMat_eq, stripMat_eq, stripMatG_mul (by norm_num) hBW hMw,
    stripMatG_mul (by norm_num) hR hBw, h]

theorem wf_s3 : wfMat SevenLocal.s3 = true := by decide +kernel
theorem wf_s4 : wfMat SevenLocal.s4 = true := by decide +kernel
theorem wf_f : wfMat SevenLocal.f = true := by decide +kernel
theorem wf_u1 : wfMat SevenLocal.u1 = true := by decide +kernel
theorem wf_u2 : wfMat SevenLocal.u2 = true := by decide +kernel

end CFSG.LeanEval.Ore.P7K
