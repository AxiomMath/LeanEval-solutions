module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 9 (order 4, class size 573804000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C9

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((4153, false), (2000, false)), ((4097, false), (4809, false)), ((1, false), (10111, false)), ((4102, false), (10145, false)), ((4126, false), (9174, false)), ((4125, false), (15322, false)), ((4360, false), (8824, false)), ((50, false), (3706, false)), ((4146, false), (14086, false)), ((4148, false), (14313, false)), ((259, false), (8253, false)), ((302, false), (6593, false)), ((4102, false), (6431, false)), ((293, false), (12032, false)), ((4154, false), (9690, false)), ((4362, false), (1259, false)), ((4353, false), (14190, false)), ((4125, false), (9981, false)), ((319, false), (7718, false)), ((8, false), (11487, false)), ((4381, false), (9981, false)), ((308, false), (7718, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(989, false), (11760, false), (19889, false), (32969, false), (73063, false), (131120, false), (265218, false), (530938, false), (1054993, false), (2100226, false)]
@[expose] def uL : List (ℕ × Bool) := [(793, false), (852, false), (611, false), (513, false), (177, false), (134, false), (339, false), (571, false), (31, false), (372, false)]
@[expose] def fN (i : Fin 10) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 10) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (202, false), (1034, false), (4583, false), (3468, false), (505, false), (5336, false), (7667, false), (7213, false), (2451, false), (6630, false), (2364, false), (7616, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [373, 968, 898, 591, 624, 895, 187, 106, 54, 381, 906, 775, 598, 372, 595, 623, 305, 603, 992, 882, 603, 992]
@[expose] def aRed (j : Fin 22) (i : Fin 10) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((277999, false), (4056918, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3391734, false), (1269432, false))
@[expose] def bL (i : Fin 10) : Bool := (36 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C9
