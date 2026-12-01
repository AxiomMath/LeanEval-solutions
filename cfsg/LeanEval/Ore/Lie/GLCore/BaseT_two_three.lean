module

public import LeanEval.Ore.Lie.GLCore.BaseGow

/-! Generated table (numerics/glcore/gen): classes of `GL_3(F_2)` as lists of companion blocks. -/

public section

namespace CFSG.LeanEval.Ore.GLCore

def ents_two_three : List Ent := [
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 1,
  Ent.zrow 1,
  Ent.zrow 2,
  Ent.cyc [[0,1,0],[0,1,1],[1,0,1]] [[0,1,0],[0,1,1],[1,0,1]] [[1,0,0],[0,0,1],[0,1,1]] [[1,0,0],[0,0,1],[0,1,1]],
  Ent.zrow 1,
  Ent.zrow 1,
  Ent.rk1 [0,1,1] [0,1,1],
  Ent.cyc [[1,1,0],[1,1,1],[0,1,0]] [[1,1,0],[1,0,1],[1,1,1]] [[1,1,0],[0,1,0],[0,0,1]] [[1,1,0],[0,1,0],[0,1,1]],
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 2,
  Ent.rk1 [1,1,0] [1,1,0],
  Ent.zrow 2,
  Ent.cyc [[1,1,1],[1,0,1],[0,1,1]] [[0,1,0],[1,1,1],[0,1,1]] [[1,1,0],[0,1,1],[0,0,1]] [[1,0,1],[0,1,1],[0,0,1]],
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.zrow 0,
  Ent.cyc [[1,1,0],[1,0,1],[1,1,1]] [[1,0,1],[1,1,1],[1,1,0]] [[1,1,0],[0,1,0],[0,1,1]] [[1,1,0],[0,1,1],[0,1,0]],
  Ent.cyc [[0,1,0],[1,0,1],[1,0,0]] [[1,0,1],[1,1,0],[0,1,0]] [[1,0,1],[0,1,1],[0,1,0]] [[1,1,1],[0,1,0],[0,0,1]],
  Ent.cyc [[0,1,0],[0,1,1],[1,0,1]] [[0,0,1],[1,0,1],[0,1,0]] [[1,0,0],[0,0,1],[0,1,1]] [[1,0,0],[0,1,0],[0,0,1]],
  Ent.cyc [[1,1,0],[0,0,1],[1,0,1]] [[1,1,1],[0,1,1],[1,1,0]] [[1,1,1],[0,0,1],[0,1,0]] [[1,1,0],[0,0,1],[0,1,1]]]

theorem table_two_three : tableOk 2 3 ([1, 1, 0, 1] : List (ZMod 2)) (allLists ([0, 1] : List (ZMod 2)) 3 3)
    ents_two_three = true := by decide +kernel

theorem glob_two_three : globOk 2 3 ([1, 1, 0, 1] : List (ZMod 2)) = true := by decide +kernel

theorem noneg_two_three : ents_two_three.all (fun t => !t.isNeg) = true := by decide +kernel

end CFSG.LeanEval.Ore.GLCore
