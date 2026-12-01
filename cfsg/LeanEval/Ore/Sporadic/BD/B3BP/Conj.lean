module

public import LeanEval.Ore.Sporadic.BD.B3BBuild
public import LeanEval.Ore.Sporadic.B.SlpB3.Fact

/-!
# B-3B piece `ConjData` and the chosen data `D0`

`D0` must become an EXPLICIT `ConjData B` (the certificate's 8 basis images and `n₀, n₁`, as words /
matrices in the 4370-dim model), not `Classical.choice`: the other pieces (`BD/B3BP/*.lean`) are
statements about `D0` and can only be proved for explicit data.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic

/-- piece `ConjData`: an embedding of `3^{1+8}` into `B` -/
theorem conj_exists : ConjStmt := ⟨CFSG.LeanEval.Ore.SlpB3.conjB⟩

/-- the chosen `ConjData B`: the explicit certificate data (`B/SlpB3`) -/
@[expose] noncomputable def D0 : ConjData B := CFSG.LeanEval.Ore.SlpB3.conjB

end CFSG.LeanEval.Ore.BD.B3B
