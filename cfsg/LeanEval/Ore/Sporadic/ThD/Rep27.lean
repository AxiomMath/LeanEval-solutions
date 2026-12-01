module

public import LeanEval.Ore.Sporadic.Th3B.C27a
public import LeanEval.Ore.Sporadic.Th3B.C27b
public import LeanEval.Ore.Sporadic.Th3B.C27c
public import LeanEval.Ore.Sporadic.ThD.Bridge

/-!
# Th, Ore: the representatives of `27a`, `27b`, `27c`

`rep27a`, `rep27b` : the corpus words of the `3B` chain (`Th3B/Reps.lean`, order 27 with `g^9 = zJ`); the
centraliser bound `|C_J(g)| ≤ 27` is `Th3B.card_cent_rep27a_le/b` (17496 distinct conjugates inside `C_J(zJ)`).
`27c` is taken to be the inverse of `27b`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th

theorem rep_27a_spec : RepSpec 35 (thEquivJ.symm Th3B.rep27a) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm Th3B.rep27a)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using Th3B.orderOf_rep27a
  · have h1 := card_cent_thEquivJ (thEquivJ.symm Th3B.rep27a)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using Th3B.card_cent_rep27a_le

theorem rep_27b_spec : RepSpec 36 (thEquivJ.symm Th3B.rep27b) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm Th3B.rep27b)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using Th3B.orderOf_rep27b
  · have h1 := card_cent_thEquivJ (thEquivJ.symm Th3B.rep27b)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using Th3B.card_cent_rep27b_le

theorem rep_27c_spec : RepSpec 37 (thEquivJ.symm Th3B.rep27b)⁻¹ := by
  obtain ⟨h1, h2, -⟩ := rep_27b_spec
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · rw [orderOf_inv]; simpa [ord] using h1
  · rw [card_centralizer_inv]; simpa [cc] using h2

theorem rep_27a : HasRep 35 := ⟨_, rep_27a_spec⟩

theorem rep_27b : HasRep 36 := ⟨_, rep_27b_spec⟩

theorem rep_27c : HasRep 37 := ⟨_, rep_27c_spec⟩

end CFSG.LeanEval.Ore.ThD
