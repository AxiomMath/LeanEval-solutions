module

public import LeanEval.Ore.Sporadic.ThD.Basic
public import LeanEval.Ore.Sporadic.ThM.Inst3

/-!
# Th, Ore: class `6a` (from Th-M2: `W_c6aK`, a commutator word in `x y` lying in `M = C(a)`)
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.LeanEval.Ore.ThM

theorem rep_6a_spec : RepSpec 8 r_c6aK := repSpec_c6aK

theorem rep_6a : HasRep 8 := ⟨_, rep_6a_spec⟩

theorem rep_6c : HasRep 10 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_c6c⟩

end CFSG.LeanEval.Ore.ThD
