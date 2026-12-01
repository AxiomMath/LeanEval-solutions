module

public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.Th.Class21a

/-!
# Th, Ore: `21a`

The register `el7 1 = r31 ∈ C_J(z7)` has order `21` and `|C_J(el7 1)| ≤ 21`
(`Th7.Th_cent_21a`: `x ^ 18 = z7`, and the explicit list of `C_J(z7)`, `thSeven_complete`).
`comm_21a` is automatic (`comm_odd_unique`: the signature `(21, 21)` is unique).
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th

theorem rep_21a_spec : RepSpec 30 (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 1)) := by
  obtain ⟨ho, hc⟩ := CFSG.LeanEval.Ore.Th7.Th_cent_21a
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 1))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using ho
  · have h1 := card_cent_thEquivJ (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 1))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using hc

/-- `21a` -/
theorem rep_21a : HasRep 30 := ⟨_, rep_21a_spec⟩

end CFSG.LeanEval.Ore.ThD
