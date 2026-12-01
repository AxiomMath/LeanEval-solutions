module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Core
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5W3

public section

namespace CFSG.LeanEval.Ore.M3B.H5

open CFSG.LeanEval.Ore.M3B

theorem el30 : ∃ h ∈ rhoH0.range, (S1 ^ 3 * S2 ^ 0) * h = h * S1 :=
  el_aux chkH30 cS1 (by decide +kernel)

theorem el31 : ∃ h ∈ rhoH0.range, (S1 ^ 3 * S2 ^ 1) * h = h * S1 :=
  el_aux chkH31 cS1 (by decide +kernel)

theorem el32 : ∃ h ∈ rhoH0.range, (S1 ^ 3 * S2 ^ 2) * h = h * S2 :=
  el_aux chkH32 cS2 (by decide +kernel)

theorem el33 : ∃ h ∈ rhoH0.range, (S1 ^ 3 * S2 ^ 3) * h = h * S1 :=
  el_aux chkH33 cS1 (by decide +kernel)

theorem el34 : ∃ h ∈ rhoH0.range, (S1 ^ 3 * S2 ^ 4) * h = h * S2 :=
  el_aux chkH34 cS2 (by decide +kernel)

theorem el40 : ∃ h ∈ rhoH0.range, (S1 ^ 4 * S2 ^ 0) * h = h * S1 :=
  el_aux chkH40 cS1 (by decide +kernel)

theorem el41 : ∃ h ∈ rhoH0.range, (S1 ^ 4 * S2 ^ 1) * h = h * S2 :=
  el_aux chkH41 cS2 (by decide +kernel)

end CFSG.LeanEval.Ore.M3B.H5

end
