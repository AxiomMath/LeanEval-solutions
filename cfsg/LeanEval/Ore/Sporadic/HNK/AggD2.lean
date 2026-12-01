module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.D2_0

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggD2 : ∀ x, 0 ≤ x → x < 660 → PD2 x :=
  (chkD2_spec D2_0)

end CFSG.LeanEval.Ore.HNK
