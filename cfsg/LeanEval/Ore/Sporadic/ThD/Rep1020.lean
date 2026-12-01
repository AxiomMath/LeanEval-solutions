module

public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.Th.Cent5Ord10

/-!
# Th, Ore: concrete representatives of `10a` and `20a`

`10a`: `c5 * el5 268` (order 10, `|C| ≤ 120`), `20a`: `c5 * el5 227` (order 20, `|C| ≤ 20`), transported
along `thEquivJ`; `c5` and `el5 i` are the corpus elements of the explicit list for `C_J(c5)`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive CFSG.LeanEval.Ore.Th5

theorem rep_10a_spec : RepSpec 17 (thEquivJ.symm (c5 * el5 268)) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm (c5 * el5 268))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using Th_order_10a
  · have h1 := card_cent_thEquivJ (thEquivJ.symm (c5 * el5 268))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using Th_cent_10a

theorem rep_20a_spec : RepSpec 29 (thEquivJ.symm (c5 * el5 227)) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm (c5 * el5 227))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using Th_order_20a
  · have h1 := card_cent_thEquivJ (thEquivJ.symm (c5 * el5 227))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using Th_cent_20a

theorem rep_10a : HasRep 17 := ⟨_, rep_10a_spec⟩

theorem rep_20a : HasRep 29 := ⟨_, rep_20a_spec⟩

end CFSG.LeanEval.Ore.ThD
