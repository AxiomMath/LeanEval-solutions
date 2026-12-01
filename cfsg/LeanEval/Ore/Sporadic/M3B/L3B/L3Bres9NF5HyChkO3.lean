module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyCode

/-!
# Hy certificate: the orbit tree of `v0`, nodes `1920..2559`
-/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B.N3 (mm)

/-- tree steps of the orbit of `v0`, nodes `1920 + i` -/
theorem otree_step_3 : ∀ i < 640, 0 < 1920 + i → oPar.getD (1920 + i) 0 < 1920 + i ∧
    oLab.getD (1920 + i) 0 < 6 ∧ oList.getD (1920 + i) 0 =
      mm (cHL.getD (oLab.getD (1920 + i) 0) 0) (oList.getD (oPar.getD (1920 + i) 0) 0) := by
  decide +kernel

/-- the sorting permutation, positions `1920 + i` -/
theorem oprm_step_3 : ∀ i < 640, oPrm.getD (1920 + i) 0 < 5120 ∧ (1920 + i + 1 < 5120 →
    oList.getD (oPrm.getD (1920 + i) 0) 0 < oList.getD (oPrm.getD (1920 + i + 1) 0) 0) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
