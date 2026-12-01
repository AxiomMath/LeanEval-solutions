module

public import LeanEval.Ore.Lie.GLCore.BaseGow

/-! Generated table (numerics/glcore/gen): classes of `GL_2(F_3)` as lists of companion blocks. -/

public section

namespace CFSG.LeanEval.Ore.GLCore

def ents_three_two : List Ent := [
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 1,
  Ent.neg,
  Ent.det,
  Ent.zrow 1,
  Ent.det,
  Ent.cyc [[0,1],[1,2]] [[0,1],[1,2]] [[1,0],[0,1]] [[1,0],[0,1]],
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.cyc [[1,2],[1,1]] [[1,1],[2,1]] [[1,1],[0,1]] [[1,1],[0,2]],
  Ent.rk1 [2,1] [1,1],
  Ent.cyc [[2,2],[2,0]] [[1,2],[1,1]] [[1,2],[0,2]] [[1,1],[0,1]],
  Ent.det,
  Ent.det,
  Ent.det]

theorem table_three_two : tableOk 3 2 ([-1, 1, 1] : List (ZMod 3)) (allLists ([0, 1, 2] : List (ZMod 3)) 2 2)
    ents_three_two = true := by decide +kernel

theorem glob_three_two : globOk 3 2 ([-1, 1, 1] : List (ZMod 3)) = true := by decide +kernel

end CFSG.LeanEval.Ore.GLCore
