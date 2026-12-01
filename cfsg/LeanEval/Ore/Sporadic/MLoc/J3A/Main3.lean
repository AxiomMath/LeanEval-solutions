module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Main3a
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq0
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq1
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq2
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq3
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq4
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq5
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq6
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq7
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq8
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq9
public import LeanEval.Ore.Sporadic.MLoc.J3A.ImgEq10
public import Certificates.Kernel.Sporadic.Fi24Br.Img

/-!
# J3A: `kmJ k = wordElt (imgW k)`
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.J3A

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.KD.BrFi24 CFSG.KS.Mat3
  CertificateChecks.KernelSpor.Fi24Rels CFSG.HardMathSupport.Dickson.I271.TabMThreeA

theorem imgW_lt : ∀ w ∈ imgW, ∀ l ∈ w, l < 26 := by decide +kernel

theorem imgW_len : imgW.length = 11 := by decide +kernel

theorem wcodeL_img (k : ℕ) (hk : k < 11) : wcodeL LC (imgW.getD k []) = RB (k + 1) := by
  interval_cases k
  · exact wcodeL_img0
  · exact wcodeL_img1
  · exact wcodeL_img2
  · exact wcodeL_img3
  · exact wcodeL_img4
  · exact wcodeL_img5
  · exact wcodeL_img6
  · exact wcodeL_img7
  · exact wcodeL_img8
  · exact wcodeL_img9
  · exact wcodeL_img10

theorem kmJ_eq (k : ℕ) (hk : k < 11) : kmJ k = wordElt (imgW.getD k []) := by
  apply mat_injective
  have hmem : imgW.getD k [] ∈ imgW := by
    rw [List.getD_eq_getElem _ _ (by rw [imgW_len]; exact hk)]
    exact List.getElem_mem _
  have h1 : mat (kmJ k) = CFSG.KD.Fi24Img.img k := kmX_val k hk
  rw [h1, CertificateChecks.KernelSpor.Fi24Img.img_eq k hk,
    mat_wordElt _ (imgW_lt _ hmem), wcodeL_img k hk]

end CFSG.LeanEval.Ore.J3A
