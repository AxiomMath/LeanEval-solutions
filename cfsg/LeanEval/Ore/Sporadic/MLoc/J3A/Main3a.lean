module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Main2
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkV
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg0
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg1
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg2
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg3
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg4
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg5
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg6
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg7
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg8
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg9
public import LeanEval.Ore.Sporadic.MLoc.J3A.CkImg10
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

theorem LC_a : mat3 781 609961 (LC 0) = mat a := by
  rw [LC_zero, mat_a]
  exact mA_eq.symm

theorem LC_b : mat3 781 609961 (LC 2) = mat b := by
  rw [LC_two, mat_b]
  exact mB_eq.symm

theorem hgs : ∀ j < 13, mat3 781 609961 (LC (2 * j)) = mat (gs j) ∧
    mat3 781 609961 (LC (2 * j + 1)) = mat (gs j)⁻¹ :=
  gs_mat okV_true okI_true okW_all LC_a LC_b

theorem mat_letter (l : ℕ) (hl : l < 26) : mat3 781 609961 (LC l) = mat (pairG gs l) := by
  have h := hgs (l / 2) (by omega)
  unfold pairG
  split_ifs with he
  · have e : 2 * (l / 2) = l := by omega
    rw [e] at h; exact h.1
  · have e : 2 * (l / 2) + 1 = l := by omega
    rw [e] at h; exact h.2

theorem mat_wordElt (w : List ℕ) (hw : ∀ l ∈ w, l < 26) :
    mat (wordElt w) = mat3 781 609961 (wcodeL LC w) := by
  rw [(wcodeL_spec (Q_of_okV okV_true) w hw).2]
  unfold wordElt
  show matHom _ = _
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l hl
  exact (mat_letter l (hw l hl)).symm

end CFSG.LeanEval.Ore.J3A
