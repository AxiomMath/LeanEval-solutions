module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULABase
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULAModel
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULAAffine
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULAInfty

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Universal local acyclicity of the pencil (Sawin–Shusterman, Lemmas 2.4 and 2.5)

Umbrella module: `ULABase` (basic setup), `ULAModel` (coordinate model, hyperplane maps),
`ULAAffine` (affine SNC charts), `ULAInfty` (charts at infinity and existence of SNC charts).
-/
