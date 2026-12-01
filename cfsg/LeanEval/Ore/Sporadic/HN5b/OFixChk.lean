module

public import LeanEval.Ore.Sporadic.HN5b.ONetA
public import LeanEval.Ore.Sporadic.HN5b.ONetB
public import LeanEval.Ore.Sporadic.HN5b.KSide
public import LeanEval.Ore.Sporadic.FixKit.Defs

/-! The fixed-point count of the 5B representative on `Ω₂` (`1539000` lanes), one identity plane at a time. -/

public section

namespace HN5b

/-- the four letter nets: `aJ`, `aJ⁻¹`, `bJ`, `bJ⁻¹` -/
@[expose] noncomputable def LL (l : Nat) : Nat :=
  if l = 0 then Om.NA0 else if l = 1 then CFSG.KC.YModel.netRev 21 Om.NA0 else if l = 2 then Om.NB0
  else CFSG.KC.YModel.netRev 21 Om.NB0

theorem fix_ok : FixKit.fixOKP 21 1539000 LL 4 rep5bw 250 = true := by decide +kernel

end HN5b
