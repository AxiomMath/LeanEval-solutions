module

public import LeanEval.Ore.Sporadic.HNK.Cmd
public meta import LeanEval.Ore.Sporadic.HNK.Cmd
public meta import LeanEval.Ore.Sporadic.HNK.Meta
public meta import Lean

/-! HN chain tables as kernel constants: one meta evaluation, eleven tables
`Tab.T0 = LT` (12 letters, `l * 1140000 + x`), `T1 = PAR0`, `T2 = LAB0`, `T3 = PTS1`, `T4 = PAR1`,
`T5 = LAB1`, `T6 = POS1`, `T7 = PTS2`, `T8 = PAR2`, `T9 = LAB2`, `T10 = POS2`. -/

public section

namespace CFSG.LeanEval.Ore.HNK

meta def allM : Array (Array Nat) := Id.run do
  let ls := M.letters
  let t1 := M.tree 1
  let t2 := M.tree 2
  return #[ls.flatten, M.par0, M.lab0, t1.pts, t1.par, t1.lab, t1.pos, t2.pts, t2.par, t2.lab, t2.pos]

end CFSG.LeanEval.Ore.HNK

#krows_multi CFSG.LeanEval.Ore.HNK.Tab CFSG.LeanEval.Ore.HNK.allM
