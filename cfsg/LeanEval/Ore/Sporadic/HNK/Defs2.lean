module

public import LeanEval.Ore.Sporadic.HNK.Defs

public section

namespace CFSG.LeanEval.Ore.HNK

/-- depth bound of the trees at levels 1 and 2 (fuel `100`) -/
@[expose] noncomputable def chkD1 (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun j => iterP PAR1 100 j == 0

@[expose] noncomputable def chkD2 (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun j => iterP PAR2 100 j == 0

/-- all letter tables map into `[0, 1140000)` -/
@[expose] noncomputable def chkBnd (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun x =>
    (List.range 12).all fun l => decide (LJ l x < 1140000)

end CFSG.LeanEval.Ore.HNK
