module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF4Ok
public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverB4

/-!
# Irreducible polynomial classification over `GF(4)`, degree `≤ 6`

Packages the certified list `irrBits4` of monic irreducibles of degree `≤ 6` over `GF(4)` as `IrrOK 6 irrBits4`,
and derives the weaker degree bounds `irrOK3`, `irrOK2`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.LeanEval.Ore.ExcResidue.MatCover4

theorem irrOK6 : IrrOK 6 irrBits4 :=
  ⟨fun p hm hi hX hd => irr_classify4 p hm hi hX hd, irrBits4_lt, irrBits4_ne⟩

theorem irrOK3 : IrrOK 3 irrBits4 :=
  ⟨fun p a b c d => irrOK6.cls p a b c (by omega), irrOK6.lt, irrOK6.ne⟩

theorem irrOK2 : IrrOK 2 irrBits4 :=
  ⟨fun p a b c d => irrOK6.cls p a b c (by omega), irrOK6.lt, irrOK6.ne⟩

end CFSG.LeanEval.Ore.ExcResidue
