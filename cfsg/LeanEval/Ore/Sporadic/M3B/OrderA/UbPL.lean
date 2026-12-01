module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL0
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL1
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL2
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL3

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

@[expose] def P0 : PLevel := factP 128 3 12 Am0 Bm0 pairs0 65520
@[expose] noncomputable def G0 : GLevel (GL (Fin 12) (ZMod 3)) := factG g0 XA0 XB0 pairs0 65520

@[expose] def P1 : PLevel := factP 128 3 12 Am1 Bm1 pairs1 12672
@[expose] noncomputable def G1 : GLevel (GL (Fin 12) (ZMod 3)) := factG g1 XA1 XB1 pairs1 12672

@[expose] def P2 : PLevel := directP Am2 360
@[expose] noncomputable def G2 : GLevel (GL (Fin 12) (ZMod 3)) := directG g2 XA2 360

@[expose] def P3 : PLevel := directP Am3 3
@[expose] noncomputable def G3 : GLevel (GL (Fin 12) (ZMod 3)) := directG g3 XA3 3

@[expose] def PL : ℕ → PLevel := fun a =>
  if a = 0 then P0 else if a = 1 then P1 else if a = 2 then P2 else if a = 3 then P3 else ⟨0, fun _ => 0⟩

@[expose] noncomputable def GL' : ℕ → GLevel (GL (Fin 12) (ZMod 3)) := fun a =>
  if a = 0 then G0 else if a = 1 then G1 else if a = 2 then G2 else if a = 3 then G3 else ⟨0, fun _ => 1⟩

end CFSG.LeanEval.Ore.M3B
