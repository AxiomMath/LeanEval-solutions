module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF4Ok8
public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverB4

/-!
# Irreducible polynomial classification over `GF(4)`, degree `≤ 8`

Packages the certified list `irrBits4_8` of monic irreducibles of degree `≤ 8` over `GF(4)` (bit-encoded) as
`IrrOK 8 irrBits4_8`, for use in the matrix-cover certificates.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.LeanEval.Ore.ExcResidue.MatCover4

/-- the monic irreducibles of degree `≤ 8` over `GF4` (codes `lo + 512 hi`, `X` excluded) -/
theorem irrOK8 : IrrOK 8 irrBits4_8 :=
  ⟨fun p hm hi hX hd => irr_classify4_8 p hm hi hX hd, irrBits4_lt8, irrBits4_ne8⟩

end CFSG.LeanEval.Ore.ExcResidue
