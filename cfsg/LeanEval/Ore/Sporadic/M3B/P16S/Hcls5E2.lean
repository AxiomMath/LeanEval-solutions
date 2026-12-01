module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Core
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5W2

public section

namespace CFSG.LeanEval.Ore.M3B.H5

open CFSG.LeanEval.Ore.M3B

theorem el20 : ∃ h ∈ rhoH0.range, (S1 ^ 2 * S2 ^ 0) * h = h * S1 :=
  el_aux chkH20 cS1 (by decide +kernel)

theorem el21 : ∃ h ∈ rhoH0.range, (S1 ^ 2 * S2 ^ 1) * h = h * S2 :=
  el_aux chkH21 cS2 (by decide +kernel)

theorem el22 : ∃ h ∈ rhoH0.range, (S1 ^ 2 * S2 ^ 2) * h = h * S1 :=
  el_aux chkH22 cS1 (by decide +kernel)

theorem el23 : ∃ h ∈ rhoH0.range, (S1 ^ 2 * S2 ^ 3) * h = h * S2 :=
  el_aux chkH23 cS2 (by decide +kernel)

theorem el24 : ∃ h ∈ rhoH0.range, (S1 ^ 2 * S2 ^ 4) * h = h * S1 :=
  el_aux chkH24 cS1 (by decide +kernel)

end CFSG.LeanEval.Ore.M3B.H5

end
