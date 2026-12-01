module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.Defs
public import Mathlib.Tactic.FinCases

/-!
# F4(3), Levi a: the carrier of the cover certificate

`F3`, `LGrp`, `incG1`, `thetaW`, `partner` now live in `F4Three/Defs.lean`; this file adds `mkL`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

/-- Build an element of `LGrp` from explicit matrices; the inverse of the `GL₂` part is given, so
that the kernel can evaluate products without `Ring.inverse`. -/
def mkL (a : Matrix (Fin 3) (Fin 3) F3) (b b' : Matrix (Fin 2) (Fin 2) F3) : LGrp :=
  if h : a.det = 1 ∧ b * b' = 1 ∧ b' * b = 1 then (⟨a, h.1⟩, ⟨b, b', h.2.1, h.2.2⟩) else 1

end CFSG.LeanEval.Ore.ExcResidue.F4Three
