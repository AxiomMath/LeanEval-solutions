module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 5 (order 4, class size 13662000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C5

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((968291, false), (4, false)), ((1038024, false), (0, false)), ((432955, false), (0, false)), ((863550, false), (0, false)), ((723397, false), (4, false)), ((517078, false), (0, false)), ((897565, false), (0, false)), ((8705, false), (4, false)), ((310854, false), (0, false)), ((622294, false), (4, false)), ((808180, false), (4, false)), ((165045, false), (4, false)), ((254895, false), (4, false)), ((866316, false), (6, false)), ((1018336, false), (6, false)), ((615974, false), (0, false)), ((800724, false), (4, false)), ((561906, false), (4, false)), ((668026, false), (2, false)), ((373122, false), (6, false)), ((571329, false), (2, false)), ((125168, false), (4, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(31928, false), (37060, false), (73322, false), (145928, false), (262919, false), (540607, false), (1060058, false), (2111827, false)]
@[expose] def uL : List (ℕ × Bool) := [(105, false), (38, false), (107, false), (237, false), (742, false), (736, false), (616, false), (202, false)]
@[expose] def fN (i : Fin 8) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 8) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (8792, false), (0, false), (0, false), (0, false), (9507, false), (0, false), (5748, false), (9219, false), (2769, false), (7848, false), (467, false), (12229, false), (7247, false), (1470, false), (7989, false), (2989, false), (4210, false), (10183, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [138, 5, 53, 92, 108, 50, 229, 60, 61, 203, 187, 253, 233, 223, 78, 5, 234, 92, 76, 2, 117, 240]
@[expose] def aRed (j : Fin 22) (i : Fin 8) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2356179, false), (3683002, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((1038441, false), (639997, false))
@[expose] def bL (i : Fin 8) : Bool := (28 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C5
