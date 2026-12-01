module

public import LeanEval.Ore.Sporadic.B.P7K.RkGen
public import LeanEval.Ore.Sporadic.B.P7K.RkIC
public import LeanEval.Ore.Sporadic.B.P7K.RkIW

/-!
# P7K: matrices of the letters `gl l`, `l ∈ {0,…,4,7,8,9}`
-/

set_option maxRecDepth 100000

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint CFSG.KC.BM CFSG.KC.BM.P7R

theorem mul1' {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := stripMat_mul1 hA hB h

theorem bMat_gl0 : bMat (gl 0) = stripMat SevenLocal.s3 := by
  rw [show gl 0 = gGen 0 by simpa using gl_lt 0]; exact bMat_gGen0
theorem bMat_gl1 : bMat (gl 1) = stripMat SevenLocal.s4 := by
  rw [show gl 1 = gGen 1 by simpa using gl_lt 1]; exact bMat_gGen1
theorem bMat_gl2 : bMat (gl 2) = stripMat SevenLocal.f := by
  rw [show gl 2 = gGen 2 by simpa using gl_lt 2]; exact bMat_gGen2
theorem bMat_gl3 : bMat (gl 3) = stripMat SevenLocal.u1 := by
  rw [show gl 3 = gGen 3 by simpa using gl_lt 3]; exact bMat_gGen3
theorem bMat_gl4 : bMat (gl 4) = stripMat SevenLocal.u2 := by
  rw [show gl 4 = gGen 4 by simpa using gl_lt 4]; exact bMat_gGen4

theorem bMat_gl7 : bMat (gl 7) = stripMat fi := by
  rw [show gl 7 = (gGen 2)⁻¹ by simpa using gl_inv 2]
  exact bMat_inv_of bMat_gGen2 (stripMat_mul1_one wf_f wf_fi (by bm_strips4 CFSG.KC.BM.P7R.cfi 69))
theorem bMat_gl8 : bMat (gl 8) = stripMat u1i := by
  rw [show gl 8 = (gGen 3)⁻¹ by simpa using gl_inv 3]
  exact bMat_inv_of bMat_gGen3 (stripMat_mul1_one wf_u1 wf_u1i (by bm_strips4 CFSG.KC.BM.P7R.cu1i 69))
theorem bMat_gl9 : bMat (gl 9) = stripMat u2i := by
  rw [show gl 9 = (gGen 4)⁻¹ by simpa using gl_inv 4]
  exact bMat_inv_of bMat_gGen4 (stripMat_mul1_one wf_u2 wf_u2i (by bm_strips4 CFSG.KC.BM.P7R.cu2i 69))

end CFSG.LeanEval.Ore.P7K
