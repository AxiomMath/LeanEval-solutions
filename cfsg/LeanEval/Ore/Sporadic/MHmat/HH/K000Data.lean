module

public import LeanEval.Ore.Sporadic.Local.XClassId
public import LeanEval.Ore.Sporadic.MHmat.MTab

/-! M H-Hmat, Co1 class 0 (identity): data. -/

public section

namespace CFSG.LeanEval.Ore.M.Hmat.K000

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M

set_option maxRecDepth 100000

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := x
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((10401459, false), (0, false)), ((4115739, false), (0, false)), ((8478400, false), (0, false)), ((898237, false), (0, false)), ((11156629, false), (0, false)), ((3078671, false), (0, false)), ((2777570, false), (0, false)), ((11670420, false), (0, false)), ((4361252, false), (0, false)), ((10170738, false), (0, false)), ((10966664, false), (0, false)), ((3942423, false), (0, false)), ((1240205, false), (0, false)), ((8219101, false), (0, false)), ((6078738, false), (0, false)), ((5243654, false), (0, false)), ((222048, false), (0, false)), ((16059654, false), (0, false)), ((13792195, false), (0, false)), ((4456559, false), (0, false)), ((3390673, false), (0, false)), ((10147636, false), (0, false)), ((7303656, false), (0, false)), ((14120190, false), (0, false))]
@[expose] def pre (j : Fin 24) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def uL : List (ℕ × Bool) := [(13536504, false), (3423716, false), (5630794, false), (8212517, false), (1746081, false), (1494171, false), (5120647, false), (1219699, false), (6467590, false), (3624004, false), (8348339, false), (7598759, false), (2442, false), (3414, false), (3628, false), (2485, false), (3596, false), (4081, false), (1647, false), (1113, false), (3774, false), (3850, false), (3405, false), (1, false)]
@[expose] def uN (i : Fin 24) : ℕ × Bool := uL.getD i (0, false)
@[expose] def aL : List ℕ := [8388608, 10379264, 4321280, 1679360, 4710400, 81920, 11182080, 13221888, 16683008, 9777152, 8183808, 11567104, 975620, 3397214, 11318454, 15105500, 6169276, 16363858, 14276370, 3626442, 3092234, 14347584, 2590100, 2542531]
@[expose] def aRed (j : Fin 24) (i : Fin 24) : Bool := (aL.getD j 0).testBit i

theorem hgij : gTM 0 23 = true := by decide +kernel
theorem hdual : ∀ i j : Fin 24, commT gTM qTM (2 ^ (i : ℕ), false) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hred : ∀ j : Fin 24, 2 ^ (j : ℕ) = (XData.uprodT gTM qTM uN (aRed j)).1 := by decide +kernel
theorem hpre : ∀ j : Fin 24, (XData.WtT gTM qTM iTM iiTM x y (pre j).1 (pre j).2).1 = 2 ^ (j : ℕ) := by
  decide +kernel

end CFSG.LeanEval.Ore.M.Hmat.K000
