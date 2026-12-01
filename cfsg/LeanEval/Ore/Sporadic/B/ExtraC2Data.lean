module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 2 (order 2, class size 1024650): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C2

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1511427, false), (0, false)), ((273151, false), (0, false)), ((1156106, false), (1, false)), ((513518, false), (16, false)), ((360788, false), (1, false)), ((1245538, false), (1, false)), ((449961, false), (1, false)), ((454872, false), (17, false)), ((1439151, false), (17, false)), ((463259, false), (1, false)), ((1078614, false), (16, false)), ((462661, false), (1, false)), ((56913, false), (17, false)), ((1114829, false), (0, false)), ((217111, false), (0, false)), ((122908, false), (16, false)), ((405584, false), (17, false)), ((86882, false), (0, false)), ((37590, false), (1, false)), ((1223656, false), (16, false)), ((299689, false), (0, false)), ((1059954, false), (17, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(202, false), (638, false), (1134, false), (2310, false), (4131, false), (8221, false), (16723, false), (32798, false), (65557, false), (131113, false), (262161, false), (524582, false), (1048580, false), (2097237, false)]
@[expose] def uL : List (ℕ × Bool) := [(4126, false), (71084, false), (71883, false), (69909, false), (180, false), (71324, false), (67076, false), (73025, false), (67432, false), (68772, false), (66044, false), (67329, false), (68346, false), (71478, false)]
@[expose] def fN (i : Fin 14) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 14) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (319, false), (97, false), (101, false), (0, false), (372, false), (353, false), (321, false), (261, false), (72, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [12311, 5391, 2239, 16095, 13239, 9929, 8449, 7633, 12520, 9652, 1645, 7404, 4313, 10, 13794, 182, 11046, 6230, 13185, 2961, 3652, 11632]
@[expose] def aRed (j : Fin 22) (i : Fin 14) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3560202, false), (3940070, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((1238823, false), (1713815, false))
@[expose] def bL (i : Fin 14) : Bool := (10829 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C2
