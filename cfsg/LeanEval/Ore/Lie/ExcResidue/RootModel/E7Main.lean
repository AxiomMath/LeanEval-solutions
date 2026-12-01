module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.E7Tab.Layer_p1
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E7Tab.Layer_p2
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E7Tab.Layer_m1
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E7Tab.Layer_m2

/-! `hgr` for the E7(3) word S7 on the four radical layers (generated). -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcSmall

/-- The hypothesis `hgr` of `radical_fpf_of_graded` (`d > 0`) and its opposite version (`d < 0`)
for `c = ∏ letters of S7`, `J = pathSet nodeE7`, over `𝔽₃`. -/
theorem hgr_E7_F3 (d : ℤ) (hd : d = 1 ∨ d = 2 ∨ d = -1 ∨ d = -2) :
    ∀ A ∈ adGraded Tag.E7 (ZMod 3) (pathSet nodeE7) d,
      (cUnit Tag.E7 3 E7Data.word).val * A = A * (cUnit Tag.E7 3 E7Data.word).val → A = 0 := by
  rcases hd with rfl | rfl | rfl | rfl
  exacts [E7Tab.fpf_p1, E7Tab.fpf_p2, E7Tab.fpf_m1, E7Tab.fpf_m2]

end CFSG.LeanEval.Ore.ExcResidue.RM
