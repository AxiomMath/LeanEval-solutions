module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Core
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5W1

public section

namespace CFSG.LeanEval.Ore.M3B.H5

open CFSG.LeanEval.Ore.M3B

theorem el01 : ∃ h ∈ rhoH0.range, (S1 ^ 0 * S2 ^ 1) * h = h * S2 :=
  el_aux chkH01 cS2 (by decide +kernel)

theorem el02 : ∃ h ∈ rhoH0.range, (S1 ^ 0 * S2 ^ 2) * h = h * S2 :=
  el_aux chkH02 cS2 (by decide +kernel)

theorem el03 : ∃ h ∈ rhoH0.range, (S1 ^ 0 * S2 ^ 3) * h = h * S2 :=
  el_aux chkH03 cS2 (by decide +kernel)

theorem el04 : ∃ h ∈ rhoH0.range, (S1 ^ 0 * S2 ^ 4) * h = h * S2 :=
  el_aux chkH04 cS2 (by decide +kernel)

theorem el10 : ∃ h ∈ rhoH0.range, (S1 ^ 1 * S2 ^ 0) * h = h * S1 :=
  el_aux chkH10 cS1 (by decide +kernel)

theorem el11 : ∃ h ∈ rhoH0.range, (S1 ^ 1 * S2 ^ 1) * h = h * S1 :=
  el_aux chkH11 cS1 (by decide +kernel)

theorem el12 : ∃ h ∈ rhoH0.range, (S1 ^ 1 * S2 ^ 2) * h = h * S1 :=
  el_aux chkH12 cS1 (by decide +kernel)

theorem el13 : ∃ h ∈ rhoH0.range, (S1 ^ 1 * S2 ^ 3) * h = h * S2 :=
  el_aux chkH13 cS2 (by decide +kernel)

theorem el14 : ∃ h ∈ rhoH0.range, (S1 ^ 1 * S2 ^ 4) * h = h * S2 :=
  el_aux chkH14 cS2 (by decide +kernel)

end CFSG.LeanEval.Ore.M3B.H5

end
