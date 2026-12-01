module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Core
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5W4

public section

namespace CFSG.LeanEval.Ore.M3B.H5

open CFSG.LeanEval.Ore.M3B

theorem el42 : ∃ h ∈ rhoH0.range, (S1 ^ 4 * S2 ^ 2) * h = h * S2 :=
  el_aux chkH42 cS2 (by decide +kernel)

theorem el43 : ∃ h ∈ rhoH0.range, (S1 ^ 4 * S2 ^ 3) * h = h * S1 :=
  el_aux chkH43 cS1 (by decide +kernel)

theorem el44 : ∃ h ∈ rhoH0.range, (S1 ^ 4 * S2 ^ 4) * h = h * S1 :=
  el_aux chkH44 cS1 (by decide +kernel)

end CFSG.LeanEval.Ore.M3B.H5

end
