module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.T2_0

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggT2 : ∀ x, 0 ≤ x → x < 660 → PT2 x :=
  (chkT2_spec T2_0)

end CFSG.LeanEval.Ore.HNK
