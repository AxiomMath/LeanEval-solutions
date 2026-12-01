module

public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.Local.CyclicTh19

/-!
# Th, Ore: `19a` from the cyclic-Sylow centraliser bound (s-cyclic, `th_card_centralizer_19_J`)
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th

set_option maxRecDepth 100000

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000 in
/-- `19a` -/
theorem rep_19a_spec : RepSpec 28 (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp.slpJ a b
    CFSG.LeanEval.Ore.Cyclic.Th19.prog19 30)) := by
  obtain ⟨hz, -⟩ := CFSG.LeanEval.Ore.Cyclic.Th19.witness
  set y : J := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp.slpJ a b
    CFSG.LeanEval.Ore.Cyclic.Th19.prog19 30 with hy
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm y)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using hz
  · have h1 := card_cent_thEquivJ (thEquivJ.symm y)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1, CFSG.LeanEval.Ore.Cyclic.Th19.th_card_centralizer_19_J y hz]
    simp [cc]

theorem rep_19a : HasRep 28 := ⟨_, rep_19a_spec⟩

end CFSG.LeanEval.Ore.ThD
