module

public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.Th.Class1428

/-!
# Th, Ore: `14a` and `28a`

`el7 73` (order 14) and `el7 645` (order 28) are elements of the explicit list of `C_J(z7)` with
`x ^ 4 = z7`, resp. `x ^ 12 = z7`; `Th7.Th_cent_14a`, `Th7.Th_cent_28a`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th

theorem rep_14a_spec : RepSpec 23 (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 73)) := by
  obtain ⟨ho, hc⟩ := CFSG.LeanEval.Ore.Th7.Th_cent_14a
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 73))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using ho
  · have h1 := card_cent_thEquivJ (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 73))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using hc

/-- `14a` -/
theorem rep_14a : HasRep 23 := ⟨_, rep_14a_spec⟩

theorem rep_28a_spec : RepSpec 38 (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 645)) := by
  obtain ⟨ho, hc⟩ := CFSG.LeanEval.Ore.Th7.Th_cent_28a
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 645))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using ho
  · have h1 := card_cent_thEquivJ (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 645))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using hc

/-- `28a` -/
theorem rep_28a : HasRep 38 := ⟨_, rep_28a_spec⟩

end CFSG.LeanEval.Ore.ThD
