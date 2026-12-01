module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 13 (order 4, class size 6885648000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C13

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((330797, false), (5, false)), ((293862, false), (20, false)), ((369748, false), (18, false)), ((116525, false), (0, false)), ((129371, false), (16, false)), ((14848, false), (17, false)), ((54307, false), (5, false)), ((122734, false), (6, false)), ((13258, false), (4, false)), ((1202, false), (16, false)), ((32856, false), (4, false)), ((76735, false), (18, false)), ((26617, false), (4, false)), ((344160, false), (22, false)), ((332779, false), (21, false)), ((362773, false), (18, false)), ((44577, false), (0, false)), ((306489, false), (4, false)), ((53998, false), (22, false)), ((128705, false), (20, false)), ((79139, false), (0, false)), ((299794, false), (5, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(17869, false), (36601, false), (67041, false), (138034, false), (264256, false), (526214, false), (1051931, false), (2098215, false)]
@[expose] def uL : List (ℕ × Bool) := [(4121, false), (59, false), (4198, false), (44, false), (103, false), (72, false), (4184, false), (123, false)]
@[expose] def fN (i : Fin 8) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 8) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (1653, false), (11492, false), (13213, false), (1024, false), (12913, false), (0, false), (2433, false), (12046, false), (11582, false), (14032, false), (9756, false), (9892, false), (2120, false), (1789, false), (5665, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [195, 251, 133, 162, 183, 47, 130, 61, 128, 78, 47, 162, 215, 197, 118, 76, 252, 90, 32, 162, 162, 246]
@[expose] def aRed (j : Fin 22) (i : Fin 8) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((4061486, false), (131601, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((690736, false), (950180, false))
@[expose] def bL (i : Fin 8) : Bool := (71 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C13
