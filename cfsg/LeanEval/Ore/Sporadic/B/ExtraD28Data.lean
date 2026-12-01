module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 28 (E1) (order 6, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D28

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((895095, false), (6, false)), ((815579, false), (6, false)), ((939869, false), (4, false)), ((127192, false), (6, false)), ((990191, false), (0, false)), ((422080, false), (0, false)), ((411333, false), (2, false)), ((384553, false), (0, false)), ((286103, false), (0, false)), ((63170, false), (2, false)), ((838121, false), (0, false)), ((259383, false), (2, false)), ((76914, false), (4, false)), ((546020, false), (4, false)), ((860697, false), (0, false)), ((1023211, false), (4, false)), ((858678, false), (0, false)), ((683878, false), (2, false)), ((610502, false), (4, false)), ((990281, false), (2, false)), ((558420, false), (2, false)), ((692661, false), (6, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(117306, false), (188231, false), (268169, false), (541870, false), (1067638, false), (2139238, false)]
@[expose] def uL : List (ℕ × Bool) := [(80, false), (82, false), (22, false), (320, false), (326, false), (67, false)]
@[expose] def fN (i : Fin 6) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 6) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (32441, false), (0, false), (44837, false), (0, false), (15385, false), (0, false), (37995, false), (28104, false), (4254, false), (17363, false), (6579, false), (28558, false), (32596, false), (16724, false), (48427, false), (36100, false), (31181, false), (21810, false), (38600, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [62, 3, 27, 27, 28, 58, 29, 61, 21, 56, 37, 37, 51, 60, 5, 60, 12, 9, 32, 36, 56, 26]
@[expose] def aRed (j : Fin 22) (i : Fin 6) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((478143, false), (3466259, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3935926, false), (2816292, false))
@[expose] def bL (i : Fin 6) : Bool := (45 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D28
