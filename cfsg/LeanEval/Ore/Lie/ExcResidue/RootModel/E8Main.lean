module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.E8Tab.Layer_p1
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E8Tab.Layer_p2
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E8Tab.Layer_p3
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E8Tab.Layer_m1
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E8Tab.Layer_m2
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E8Tab.Layer_m3

/-! `hgr` for the S word on the radical layers (generated). -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem hgr_E8_F3 (d : ℤ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = -1 ∨ d = -2 ∨ d = -3) :
    ∀ A ∈ adGraded Tag.E8 (ZMod 3) (pathSet nodeE8) d,
      (cUnit Tag.E8 3 E8Data.word).val * A = A * (cUnit Tag.E8 3 E8Data.word).val → A = 0 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [E8Tab.fpf_p1, E8Tab.fpf_p2, E8Tab.fpf_p3, E8Tab.fpf_m1, E8Tab.fpf_m2, E8Tab.fpf_m3]

end CFSG.LeanEval.Ore.ExcResidue.RM
