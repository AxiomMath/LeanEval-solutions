module

public import LeanEval.Ore.Sporadic.BD.B3BP.Conj
public import LeanEval.Ore.Sporadic.B.SlpB3.CuFact

/-!
# B-3B: the cube words for the explicit data `D0`

Builds `cubeB : CubeData conjB` from the certified words `repW0, repW2, repW3` and proves the piece
`CubeStmt D0`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic

open CFSG.LeanEval.Ore.SlpB3 in
/-- the cube words for the explicit data -/
noncomputable def cubeB : CubeData conjB where
  s0 := sWord conjB u0 repW0
  s2 := sWord conjB u2 repW2
  s3 := sWord conjB u3 repW3
  s0_acts := acts0
  s2_acts := acts2
  s3_acts := acts3
  s0_cube := cube0
  s2_cube := cube2
  s3_cube := cube3

/-- B-3B piece `CubeStmt` for the data `D0` (`BD/B3BP/Conj.lean`) -/
theorem Cube_D0 : CubeStmt D0 := ⟨cubeB⟩

end CFSG.LeanEval.Ore.BD.B3B
